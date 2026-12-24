import discord
import aiohttp
import asyncio
import socket
import json
import soundfile
import requests
import io
import math
from discord.ext import commands
from discord import FFmpegPCMAudio
import os
import re
import unicodedata
import time
import atexit
import sys
import shutil
import subprocess
import sqlite3
import weakref
import numpy as np
from datetime import datetime
from pathlib import Path

# この配布版の番号。起動したときの表示に使う(README.txt、CHANGELOG.txt の番号と合わせる)。
BOT_VERSION = "0.3.7.4"

# ========== パス/作業フォルダ ==========
BASE_DIR = Path(__file__).resolve().parent
TMP_DIR = BASE_DIR / "tmp"          # 音声一時ファイル専用
JSON_TMP_DIR = BASE_DIR / "json_tmp"  # JSON安全保存用。一時音声cleanupの対象外
TMP_DIR.mkdir(exist_ok=True)
JSON_TMP_DIR.mkdir(exist_ok=True)

# FFmpeg の存在確認（原因特定用。無くても即終了はしない）
if shutil.which("ffmpeg") is None:
    print("警告: ffmpeg が見つかりません。PATHを確認してください（音声再生に失敗する可能性があります）。")

# Windows環境用のイベントループ設定
if sys.platform.startswith("win") and sys.version_info < (3, 12):
    asyncio.set_event_loop_policy(asyncio.WindowsSelectorEventLoopPolicy())

# 読み上げ対象チャンネル
allowed_channel = None

# Discord intents
intents = discord.Intents.default()
intents.messages = True
intents.message_content = True
intents.guilds = True
intents.voice_states = True

# Discordへの接続(Gateway / REST / VCのWebSocket)は、IPv4を先に試し、繋がらないときだけIPv6を使う。
# *.discord.media はIPv6(AAAA)を持ち、OSの名前解決はIPv6を先に試すため、VCのWebSocketだけがIPv6で通信していた。
# 短期の観察ではIPv4のほうが安定傾向だったが、IPv6が原因とは言い切れない(別回線のIPv6でも、IPv4でも、1006は起きた)。
# そのため「IPv4優先、繋がらなければIPv6」とし、IPv6しかない回線でもそのまま動くようにしている。
# 環境変数 AISP_IP_PREFERENCE で切り替える:
#   prefer-ipv4 (既定) … IPv4を先に試し、繋がらないときだけIPv6
#   ipv4-only          … IPv4だけ(IPv6は使わない)
#   system             … OSの既定の順序(discord.pyの標準の挙動)
IP_PREFERENCE = os.environ.get("AISP_IP_PREFERENCE", "prefer-ipv4").strip().lower()
if IP_PREFERENCE not in ("prefer-ipv4", "ipv4-only", "system"):
    print(f"AISP_IP_PREFERENCE の値が不正です({IP_PREFERENCE})。prefer-ipv4 を使います。")
    IP_PREFERENCE = "prefer-ipv4"


class Ipv4FirstResolver(aiohttp.abc.AbstractResolver):
    """OSの名前解決の結果を、IPv4のアドレスが先、IPv6が後になるように並べ替える(各アドレス族の中の順序は保つ)。
    aiohttpは先頭から順に接続を試し、短い待ちの後に次のアドレスへ進むので、IPv4で繋がらない場合はIPv6にフォールバックする。"""

    def __init__(self):
        self._inner = None  # created on first use: aiohttp's resolver needs a running event loop

    async def resolve(self, host, port=0, family=socket.AF_INET):
        if self._inner is None:
            self._inner = aiohttp.ThreadedResolver()
        infos = await self._inner.resolve(host, port, family=socket.AF_UNSPEC)
        return [i for i in infos if i["family"] == socket.AF_INET] + [i for i in infos if i["family"] != socket.AF_INET]

    async def close(self):
        if self._inner is not None:
            await self._inner.close()


# Bot本体
class MyBot(commands.Bot):
    def __init__(self, command_prefix, intents):
        # Botが送るメッセージでは、@everyone・@here・ロール・人への通知(メンション)を、既定ですべて無効にする。
        # 辞書などに登録された言葉を、そのまま表示することがあるため。チャンネルへのリンク(<#ID>)の表示には影響しない。
        # 通知が必要な送信を足すときは、その送信にだけ allowed_mentions を指定する。
        super().__init__(command_prefix=command_prefix, intents=intents, allowed_mentions=discord.AllowedMentions.none())

    async def _async_setup_hook(self):
        # イベントループ内で、かつHTTPセッションが作られる(login)前に呼ばれる。voice websocketも同じセッションを使う。
        await super()._async_setup_hook()
        if IP_PREFERENCE == "ipv4-only":
            self.http.connector = aiohttp.TCPConnector(limit=0, family=socket.AF_INET)
            print("Discordへの接続はIPv4のみを使います。")
        elif IP_PREFERENCE == "prefer-ipv4":
            self.http.connector = aiohttp.TCPConnector(limit=0, resolver=Ipv4FirstResolver())
            print("Discordへの接続はIPv4を優先します(IPv4で繋がらない場合のみIPv6)。")

    async def close(self):
        # 終了シグナル(Ctrl + C など)で bot.close() が呼ばれた時、
        # Discord VCへ明示的に退出要求を送ってから終了する。
        try:
            await graceful_shutdown_voice_clients("bot_close")
        except Exception as e:
            print(f"終了時VCクリーンアップ失敗: {e}")
        await super().close()

bot = MyBot(command_prefix="!", intents=intents)

# ボイス接続管理
message_queue = {}
in_voice = {}
disconnecting_guilds = set()
generating_messages = {}
current_playing = {}
queue_consumer_tasks = {}
voice_connection_locks = {}
confirmed_voice_disconnected_guilds = set()
# discord.py はVC WebSocketが切れる(1006等)と、再接続のためにいったんVCを抜ける(channel=None)指示を自分で送る。
# その通知で即「実切断」と確定すると、待機中の投稿・生成中/再生中の1件・再接続中の新着投稿が捨てられる。
# Bot自身のchannel=Noneは、この猶予の間にVCへ戻らなかった場合だけ「実切断」とする。
VOICE_RECONNECT_GRACE_SECONDS = 10.0
# Voice側の障害が長引くと、discord.pyは channel=None → 再入室 を何度も繰り返し、猶予が毎回取り消される。
# 最初のchannel=Noneからの通算がこの秒数を超えたら、猶予を使わず従来どおり実切断として確定掃除する。
VOICE_RECONNECT_TOTAL_LIMIT_SECONDS = 60.0
# 前回のchannel=Noneからこの秒数以上空いたら、別の出来事として通算を数え直す。
VOICE_RECONNECT_EPISODE_GAP_SECONDS = 120.0
voice_reconnect_grace_tasks = {}
voice_reconnect_episode = {}  # guild_id -> (episodeの開始時刻, 直近のchannel=None時刻) [time.monotonic]
# 入り直しの「チャンネルあり」の通知は、VoiceClientが実際に接続済み(is_connected)になる前に届く。接続済みになるのを短く待ってから
# 通算を終える(終えないと、2分以内の2回目の1006で、猶予なしの即時掃除になってしまう)。
VOICE_EPISODE_POLL_SECONDS = 0.5
VOICE_EPISODE_WAIT_SECONDS = 15.0
voice_episode_end_tasks = {}
# 人間メンバーのVC在室状態は、discord.pyの可変channel.membersキャッシュと分離して追跡する。
# 自動接続の0→1遷移をイベント順どおりに判定するためだけに使用する。
auto_connect_human_members = {}
pending_human_voice_events = {}
human_voice_event_tasks = {}
# READY/GUILD_CREATEでDiscord側の在室snapshotが再構築された世代を表す。
# 古いGatewayセッション由来のpending event taskが新snapshotを上書きしないために使う。
auto_connect_membership_epoch = 0
pending_temp_deletes = set()
active_temp_deletes = set()
speaker_validation_checked_once = False
synthesis_failure_notice_state = {}
startup_voice_cleanup_done = False
shutdown_voice_cleanup_started = False
local_startup_initialized = False
command_tree_sync_succeeded = False

# Botステータス管理
presence_task = None
last_presence_text = None


# 設定ファイル
SETTINGS_FILE = BASE_DIR / "settings.json"

# 読み替え設定ファイル
REPLACEMENT_FILE = BASE_DIR / "replacement.json"
GLOBAL_REPLACEMENT_DB_FILE = BASE_DIR / "global_replacement.db"
BOT_DB_FILE = BASE_DIR / "bot.db"
DB_FORMAT_VERSION = 2
replacement_map = {}
global_replacement_map = {}
global_replacement_loaded = False
global_replacement_meta = {}
global_replacement_load_error = ""

# SQLite設定キャッシュ（キーは guild_id の文字列）
guild_settings = {}
bot_db_initialized = False

# JSON退避ファイル保持数（SQLite移行までの安全策。古い退避ファイルの無限増殖を防ぐ）
JSON_RETAIN_BROKEN_FILES = 5
JSON_RETAIN_MIGRATED_FILES = 5

# ユーザー辞書・音声生成の安全上限
DICT_ORIGINAL_MAX_LENGTH = 100
DICT_REPLACEMENT_MAX_LENGTH = 500
MAX_TTS_SEGMENTS_PER_MESSAGE = 50

# 自動接続は、人がVCに入った直後ではなく、この秒数だけ待ってから行う。
# 入室直後はDiscord側の音声サーバー割当が終わっておらず、同時に接続すると4006や「Disconnected from voice by force」で
# 一度切られて再入室になる(実Discordで検証: 待機0秒は9回中7回、1秒以上は27回中0回)。
AUTO_CONNECT_SETTLE_SECONDS = 1.5

# AivisSpeech API設定
AIVIS_API_URL = "http://127.0.0.1:10101"
DEFAULT_SPEAKER = "1878365376"
DEFAULT_SPEAKER_NAME = "コハク"
DEFAULT_STYLE_NAME = "ノーマル"
DEFAULT_MESSAGE_LIMIT = 200

# 現在の話者設定（settings.jsonから復元。未設定時は既定値）
current_speaker = str(DEFAULT_SPEAKER)
current_speaker_name = DEFAULT_SPEAKER_NAME
current_style_name = DEFAULT_STYLE_NAME
current_message_limit = DEFAULT_MESSAGE_LIMIT

# /voice 設定中の競合防止（単一サーバー前提。複数ユーザー同時設定を避ける）
voice_config_user_id = None
voice_config_user_name = None

# requests timeout (connect, read) 秒
REQUEST_TIMEOUT = (3, 180)

# Aivis/VOICEVOX系 audio_query 安定化用（ニュートラル寄り）
AIVIS_SPEED_SCALE = 1.0
AIVIS_PITCH_SCALE = 0.0
AIVIS_INTONATION_SCALE = 1.0
AIVIS_TEMPO_DYNAMICS_SCALE = 0.8
AIVIS_VOLUME_SCALE = 1.0

# 文分割後の音声間に入れる短い無音（秒）
SEGMENT_PAUSE_SECONDS = 0.18

# 無音のあとに音声を送り直すとき、RTP タイムスタンプを、止まっていた時間ぶん進める。
# discord.py(2.7.1) の send_audio_packet は、タイムスタンプを「送ったパケットの数」だけ進める。無音の間は進まないので、
# 聞く側からは、無音のあとの最初のパケットが何秒も遅れて届いたように見える。実際の Discord で確かめたところ、これが原因と
# 疑われる「音が、話している表示(緑の枠)より約1秒遅れて聞こえる」現象が、数回の再生のあとに始まった。この補正を入れると、
# 同じ条件で遅れは出なかった(通常の通話のクライアントは、無音のあいだもタイムスタンプを進める)。
# タイムスタンプは32ビットで一周する。一度に半分(約12.4時間ぶん)を超えて進めると、聞く側で、新しい値ではなく古い値と
# 解釈されるおそれがあるため、1回に進める量に上限を付ける(上限より長い無音のあとは、上限の分だけ進める)。
RTP_CATCHUP_IDLE_SECONDS = 0.25  # これより長く送っていなかったら、補正する
RTP_CATCHUP_MAX_SECONDS = 1800   # 1回の補正で進める量の上限(30分)
_RTP_SAMPLE_RATE = 48000
_RTP_FRAME_SECONDS = 0.02


def _make_rtp_catchup_wrapper(original):
    """send_audio_packet を包む。VoiceClient ごとに、最後に送った時刻を覚える(複数サーバーでも混ざらない)。"""

    def send_audio_packet(self, data, *, encode=True):
        now = time.monotonic()
        last = getattr(self, "_rtp_last_send_monotonic", None)
        if last is not None and now - last > RTP_CATCHUP_IDLE_SECONDS:
            try:
                idle = min(max(0.0, now - last - _RTP_FRAME_SECONDS), RTP_CATCHUP_MAX_SECONDS)
                skipped = int(idle * _RTP_SAMPLE_RATE)
                self.timestamp = (int(self.timestamp) + skipped) & 0xFFFFFFFF
            except Exception:
                pass  # 補正できなくても、従来どおり送る
        self._rtp_last_send_monotonic = now
        return original(self, data, encode=encode)

    send_audio_packet._rtp_catchup = True
    return send_audio_packet


def install_rtp_timestamp_catchup() -> bool:
    original = getattr(discord.VoiceClient, "send_audio_packet", None)
    if original is None or getattr(original, "_rtp_catchup", False):
        return False
    discord.VoiceClient.send_audio_packet = _make_rtp_catchup_wrapper(original)
    return True


install_rtp_timestamp_catchup()


def rtp_catchup_installed() -> bool:
    """RTP タイムスタンプの補正が、discord.py の送信処理に入っているか。"""
    return bool(getattr(getattr(discord.VoiceClient, "send_audio_packet", None), "_rtp_catchup", False))


def startup_version_line() -> str:
    """起動したときに1行だけ出す、版の表示。"""
    state = "有効" if rtp_catchup_installed() else "無効"
    return f"読み上げBot v{BOT_VERSION} / RTP 補正: {state} / discord.py {getattr(discord, '__version__', '不明')}"


# 音声を流す準備が遅かったときだけ、かかった時間を1行、記録に残す(原因を調べるため。再生の動きは変えない)。
# ffmpeg を起動してから、最初の音声を読み出せるまでが、この秒数以上のときに出す。
SLOW_FIRST_READ_SECONDS = 0.7
last_playback_end_monotonic = None  # 前回の再生が終わった時刻 [time.monotonic](サーバーは区別しない)。起動してからまだ再生していなければ None

# 音声生成失敗通知の再送抑制（同一障害中は1回、復旧後も30分以内は再通知しない）
SYNTHESIS_FAILURE_NOTICE_COOLDOWN_SECONDS = 30 * 60

# AivisSpeech Engine との通信に使う Session(Bot全体で1つ)。環境変数やOSのプロキシ設定は使わない(trust_env = False)。
# 使うと、プロキシを設定したPCでは、127.0.0.1 宛ての通信(投稿の文章を含む)まで、プロキシへ送られることがある。
# 呼び出しは with engine_session: で囲み、requests.get / requests.post と同じく、1回ごとに接続を閉じる。
# 接続を開いたまま使い回すと、相手が先に閉じた接続へ送ってしまい、失敗することがある。
engine_session = requests.Session()
engine_session.trust_env = False


# ========== 音声生成アダプタ ==========
class AivisSpeechAdapter:
    def __init__(self):
        self.URL = AIVIS_API_URL
        self.speaker = DEFAULT_SPEAKER
        self.last_error = None

    def get_speakers(self) -> list[dict]:
        """AivisSpeech Engine の /speakers からインストール済み話者/スタイル一覧を取得する。"""
        with engine_session:
            response = engine_session.get(f"{self.URL}/speakers", timeout=(3, 10))
        response.raise_for_status()
        data = response.json()
        if not isinstance(data, list):
            raise RuntimeError("/speakers の応答形式が想定外です")
        return data

    def _make_audio_query(self, text: str, speaker: str | None = None) -> dict:
        speaker_id = str(speaker if speaker is not None else self.speaker)
        params = {"text": text, "speaker": speaker_id}
        with engine_session:
            query_response = engine_session.post(f"{self.URL}/audio_query", params=params, timeout=REQUEST_TIMEOUT)
        query_response.raise_for_status()
        audio_query = query_response.json()

        # 稀な早口/抑揚崩れ対策として、Aivis/VOICEVOX系の代表的なスケール値を固定する。
        # 未対応キーがあっても dict への代入なので問題ない。
        audio_query["speedScale"] = AIVIS_SPEED_SCALE
        audio_query["pitchScale"] = AIVIS_PITCH_SCALE
        audio_query["intonationScale"] = AIVIS_INTONATION_SCALE
        # AivisSpeech Engine 独自: 話す速さの緩急。長文で走り気味になる対策として少し抑える。
        audio_query["tempoDynamicsScale"] = AIVIS_TEMPO_DYNAMICS_SCALE
        audio_query["volumeScale"] = AIVIS_VOLUME_SCALE
        # AivisSpeech Engine では kana に通常の読み上げテキストを指定できる。
        # 空/nullの自動生成より自然なイントネーションになりやすい。
        audio_query["kana"] = text
        return audio_query

    def _synthesize_wav_bytes(self, text: str, speaker: str | None = None) -> bytes:
        self.last_error = None
        speaker_id = str(speaker if speaker is not None else self.speaker)
        audio_query = self._make_audio_query(text, speaker=speaker_id)
        with engine_session:
            audio_response = engine_session.post(
                f"{self.URL}/synthesis",
                params={"speaker": speaker_id},
                headers={"accept": "audio/wav", "Content-Type": "application/json"},
                data=json.dumps(audio_query),
                timeout=REQUEST_TIMEOUT,
            )
        audio_response.raise_for_status()
        return audio_response.content

    def save_voice(self, text: str, output_filename: str = "output.wav", speaker: str | None = None) -> bool:
        try:
            wav_data = self._synthesize_wav_bytes(text, speaker=speaker)
            with io.BytesIO(wav_data) as audio_stream:
                data, rate = soundfile.read(audio_stream)
                soundfile.write(output_filename, data, rate)
            return True
        except Exception as e:
            # 例外の文には、Engine へ送ったURLが入ることがある。そのときは、投稿の文章が、URLの形で記録(bot.log)に残る。
            # README.txt の bot.log の注意と、内容をそろえておくこと。
            self.last_error = str(e)
            print(f"音声生成エラー: {e}")
            return False

    def save_voice_segments(self, texts: list[str], output_filename: str = "output.wav", speaker: str | None = None) -> bool:
        """複数文を個別に生成してから1つのwavに結合する。長文一括生成の暴走対策。"""
        speaker_id = str(speaker if speaker is not None else self.speaker)
        texts = [t.strip() for t in texts if t and t.strip()]
        if not texts:
            return False
        if len(texts) == 1:
            return self.save_voice(texts[0], output_filename, speaker=speaker_id)

        try:
            arrays = []
            base_rate = None
            base_channels = None

            for i, text in enumerate(texts):
                wav_data = self._synthesize_wav_bytes(text, speaker=speaker_id)
                with io.BytesIO(wav_data) as audio_stream:
                    data, rate = soundfile.read(audio_stream, always_2d=True)

                if base_rate is None:
                    base_rate = rate
                    base_channels = data.shape[1]
                elif rate != base_rate:
                    raise RuntimeError(f"分割音声のサンプルレートが一致しません: {rate} != {base_rate}")

                if data.shape[1] != base_channels:
                    raise RuntimeError("分割音声のチャンネル数が一致しません")

                arrays.append(data)

                if i != len(texts) - 1 and SEGMENT_PAUSE_SECONDS > 0:
                    silence_len = max(1, int(base_rate * SEGMENT_PAUSE_SECONDS))
                    arrays.append(np.zeros((silence_len, base_channels), dtype=data.dtype))

            combined = np.concatenate(arrays, axis=0)
            soundfile.write(output_filename, combined, base_rate)
            return True
        except Exception as e:
            # save_voice と同じく、投稿の文章がURLの形で記録に残ることがある。
            self.last_error = str(e)
            print(f"分割音声生成エラー: {e}")
            return False

adapter = AivisSpeechAdapter()


# ========== JSON安全保存/読み込み ==========
def _json_timestamp() -> str:
    return datetime.now().strftime("%Y%m%d_%H%M%S_%f")


def _json_broken_path(path: Path) -> Path:
    return path.with_name(f"{path.name}.broken_{_json_timestamp()}")


def _json_bak_path(path: Path) -> Path:
    return path.with_name(f"{path.name}.bak")


def _prune_matching_files(pattern: str, *, keep: int):
    """同種の退避ファイルを新しい順に keep 件だけ残す。"""
    if keep <= 0:
        return

    try:
        files = [p for p in BASE_DIR.glob(pattern) if p.is_file()]
        files.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    except Exception as e:
        print(f"JSON退避ファイル一覧取得失敗: {pattern} ({e})")
        return

    for old_file in files[keep:]:
        try:
            old_file.unlink()
            print(f"JSON古い退避ファイル削除: {old_file.name}")
        except Exception as e:
            print(f"JSON古い退避ファイル削除失敗: {old_file.name} ({e})")


def cleanup_json_auxiliary_files():
    """JSON破損退避/migratedコピーの増え過ぎを抑える。"""
    for target in (SETTINGS_FILE, REPLACEMENT_FILE, _json_bak_path(SETTINGS_FILE), _json_bak_path(REPLACEMENT_FILE)):
        _prune_matching_files(f"{target.name}.broken_*", keep=JSON_RETAIN_BROKEN_FILES)
    for target in (SETTINGS_FILE, REPLACEMENT_FILE):
        _prune_matching_files(f"{target.name}.migrated_*", keep=JSON_RETAIN_MIGRATED_FILES)


def _load_json_file(path: Path):
    with path.open("r", encoding="utf-8") as f:
        return json.load(f)


def _move_broken_json(path: Path) -> Path | None:
    if not path.exists():
        return None
    broken = _json_broken_path(path)
    try:
        os.replace(path, broken)
        print(f"JSON破損退避: {path.name} -> {broken.name}")
        cleanup_json_auxiliary_files()
        return broken
    except Exception as e:
        print(f"JSON破損退避失敗: {path} ({e})")
        return None



def load_json_safe(path: Path, default):
    """読み込み失敗時はbrokenへ退避し、bakが読めるなら復元して返す。"""
    path = Path(path)
    bak_path = _json_bak_path(path)

    if not path.exists():
        return default

    try:
        return _load_json_file(path)
    except Exception as e:
        print(f"JSON読み込み失敗: {path.name} ({e})")
        _move_broken_json(path)

    if bak_path.exists():
        try:
            data = _load_json_file(bak_path)
            shutil.copy2(bak_path, path)
            print(f"JSONをbakから復元: {bak_path.name} -> {path.name}")
            return data
        except Exception as e:
            print(f"bak読み込み失敗: {bak_path.name} ({e})")
            _move_broken_json(bak_path)

    return default


# ========== 設定管理 ==========
def _coerce_message_limit(value, default: int = DEFAULT_MESSAGE_LIMIT) -> int:
    """読み上げ文字数上限を安全な範囲へ丸める。"""
    try:
        limit = int(value)
    except Exception:
        return default
    if 50 <= limit <= 1000:
        return limit
    return default



def _iter_aivis_style_ids(speakers: list[dict]):
    """/speakers 応答から style id を文字列で列挙する。"""
    for speaker in speakers:
        if not isinstance(speaker, dict):
            continue
        styles = speaker.get("styles") or []
        if not isinstance(styles, list):
            continue
        for style in styles:
            if not isinstance(style, dict):
                continue
            style_id = style.get("id")
            if style_id is not None:
                yield str(style_id)


def _aivis_speaker_id_exists(speakers: list[dict], speaker_id: str) -> bool:
    return str(speaker_id) in set(_iter_aivis_style_ids(speakers))


async def validate_current_speaker_on_startup():
    """起動時に各ギルドの話者IDがAivis側に存在するか軽く確認する。Bot起動は止めない。"""
    global speaker_validation_checked_once
    if speaker_validation_checked_once:
        return
    speaker_validation_checked_once = True

    try:
        speakers = await asyncio.to_thread(adapter.get_speakers)
    except Exception as e:
        print(f"Aivis話者ID確認スキップ: /speakers を取得できませんでした。Engine未起動の可能性があります。({e})")
        return

    try:
        known_ids = set(_iter_aivis_style_ids(speakers))
        targets = guild_settings or {"default": _default_guild_settings()}
        for gid, settings in targets.items():
            speaker_id = str(settings.get("speaker", DEFAULT_SPEAKER))
            if speaker_id not in known_ids:
                print(
                    "警告: 現在のAivis話者IDが /speakers に見つかりません。"
                    f" guild={gid} / speaker={speaker_id} / 表示名={settings.get('speaker_name')} / スタイル={settings.get('style_name')}。"
                    "対象モデルをAivisSpeech側へインストールするか、Discordで /set_speaker を実行してください。"
                )
    except Exception as e:
        print(f"Aivis話者ID確認中にエラー: {e}")


# ========== 読み替え管理 ==========
def _filter_replacement_pairs(data, *, source_name: str) -> dict:
    """読み替え辞書として安全な文字列ペアだけ採用する。"""
    if not isinstance(data, dict):
        print(f"{source_name} の形式が不正です。空の辞書として扱います。")
        return {}

    filtered = {}
    skipped = 0
    for original, replacement in data.items():
        if isinstance(original, str) and isinstance(replacement, str) and original:
            filtered[original] = replacement
        else:
            skipped += 1
    if skipped:
        print(f"{source_name} の不正な項目を {skipped} 件スキップしました。")
    return filtered



def _load_global_replacement_meta(conn) -> dict:
    """global_replacement.db の任意メタ情報を読む。無ければ空。"""
    try:
        rows = conn.execute("SELECT key, value FROM meta").fetchall()
    except sqlite3.Error:
        return {}
    return {str(k): str(v) for k, v in rows if k is not None and v is not None}


def load_global_replacement_map():
    """同梱 global_replacement.db を読み込む。無くてもBotは止めない。"""
    global global_replacement_map, global_replacement_loaded, global_replacement_meta, global_replacement_load_error
    global_replacement_map = {}
    global_replacement_loaded = False
    global_replacement_meta = {}
    global_replacement_load_error = ""

    if not GLOBAL_REPLACEMENT_DB_FILE.exists():
        global_replacement_load_error = "global_replacement.db が見つかりません。"
        print(f"警告: {global_replacement_load_error} グローバル辞書なしで起動します。")
        return

    try:
        db_uri = f"{GLOBAL_REPLACEMENT_DB_FILE.resolve().as_uri()}?mode=ro"
        with sqlite3.connect(db_uri, uri=True) as conn:
            rows = conn.execute(
                "SELECT original, replacement FROM global_replacement_dictionary ORDER BY original"
            ).fetchall()
            data = {original: replacement for original, replacement in rows}
            global_replacement_map = _filter_replacement_pairs(data, source_name="global_replacement.db")
            global_replacement_meta = _load_global_replacement_meta(conn)
            version = global_replacement_meta.get("version") or global_replacement_meta.get("generated_at") or "unknown"
            global_replacement_loaded = True
            print(f"global_replacement.db 読み込み完了: {len(global_replacement_map)} 件 / version={version}")
    except sqlite3.Error as e:
        global_replacement_load_error = f"global_replacement.db の読み込みに失敗しました。({e})"
        print(f"警告: {global_replacement_load_error} グローバル辞書なしで起動します。")
        global_replacement_map = {}
    except Exception as e:
        global_replacement_load_error = f"global_replacement.db の読み込み中に想定外エラー。({e})"
        print(f"警告: {global_replacement_load_error} グローバル辞書なしで起動します。")
        global_replacement_map = {}


def _combined_replacement_map() -> dict:
    """グローバル辞書にユーザー辞書を上書きした統合辞書を返す。"""
    if not global_replacement_map:
        return dict(replacement_map)
    if not replacement_map:
        return dict(global_replacement_map)

    combined = dict(global_replacement_map)
    # 同じキーはユーザー編集用 replacement.json 側を優先する。
    combined.update(replacement_map)
    return combined


def apply_replacement(text):
    """読み替え辞書を一括1回置換する。

    グローバル辞書を先に読み込み、同じキーがある場合はユーザー辞書を優先する。
    長いキーを優先しつつ、置換後の文字列に対してさらに辞書置換をかけない。
    例: GitHub -> ギットハブ、Git -> ギット が両方あっても、
    GitHub の置換結果に対して Git を再置換しない。
    """
    if not text:
        return text

    active_map = _combined_replacement_map()
    if not active_map:
        return text

    keys = [k for k in active_map.keys() if isinstance(k, str) and k]
    if not keys:
        return text

    pattern = re.compile("|".join(re.escape(k) for k in sorted(keys, key=len, reverse=True)))
    return pattern.sub(lambda m: active_map.get(m.group(0), m.group(0)), text)


# ========== SQLite設定/辞書管理 v0.3 ==========
def _now_iso() -> str:
    return datetime.now().isoformat(timespec="seconds")


def _guild_id_text(guild_id) -> str:
    return str(int(guild_id))


def _default_guild_settings() -> dict:
    return {
        "allowed_channel": None,
        "speaker": str(DEFAULT_SPEAKER),
        "speaker_name": DEFAULT_SPEAKER_NAME,
        "style_name": DEFAULT_STYLE_NAME,
        "message_limit": DEFAULT_MESSAGE_LIMIT,
        "auto_connect_channel_id": None,
        "auto_connect_enabled": False,
    }


def _coerce_channel_id(value):
    if value is None or value == "":
        return None
    try:
        return int(value)
    except Exception:
        return None


def _normalize_guild_settings(data) -> dict:
    settings = _default_guild_settings()
    if isinstance(data, dict):
        settings["allowed_channel"] = _coerce_channel_id(data.get("allowed_channel", data.get("read_channel_id")))
        settings["speaker"] = str(data.get("speaker", data.get("speaker_key", DEFAULT_SPEAKER)))
        settings["speaker_name"] = str(data.get("speaker_name", DEFAULT_SPEAKER_NAME))
        settings["style_name"] = str(data.get("style_name", DEFAULT_STYLE_NAME))
        settings["message_limit"] = _coerce_message_limit(data.get("message_limit", DEFAULT_MESSAGE_LIMIT))
        settings["auto_connect_channel_id"] = _coerce_channel_id(data.get("auto_connect_channel_id"))
        settings["auto_connect_enabled"] = bool(data.get("auto_connect_enabled", False))
        if settings["auto_connect_channel_id"] is None:
            settings["auto_connect_enabled"] = False
    return settings


def _set_legacy_globals_from_settings(settings: dict):
    """既存コード互換用のグローバル値を、代表設定として更新する。"""
    global allowed_channel, current_speaker, current_speaker_name, current_style_name, current_message_limit
    normalized = _normalize_guild_settings(settings)
    allowed_channel = normalized["allowed_channel"]
    current_speaker = str(normalized["speaker"])
    current_speaker_name = normalized["speaker_name"]
    current_style_name = normalized["style_name"]
    current_message_limit = normalized["message_limit"]
    adapter.speaker = current_speaker


def _connect_bot_db():
    conn = sqlite3.connect(BOT_DB_FILE)
    conn.row_factory = sqlite3.Row
    return conn


def _ensure_bot_db_schema(conn):
    # SQLiteはALTER TABLE前に自動でtransactionを開始するとは限らないため、
    # schema変更とdb_format_version更新をまとめてrollbackできるよう明示的に開始する。
    if not conn.in_transaction:
        conn.execute("BEGIN")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS meta (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        )
        """
    )
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS guild_settings (
            guild_id TEXT PRIMARY KEY,
            read_channel_id TEXT,
            backend TEXT NOT NULL DEFAULT 'aivis',
            speaker_key TEXT,
            speaker_name TEXT,
            style_key TEXT,
            style_name TEXT,
            message_limit INTEGER NOT NULL DEFAULT 200,
            auto_connect_channel_id TEXT,
            auto_connect_enabled INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        )
        """
    )
    columns = {row[1] for row in conn.execute("PRAGMA table_info(guild_settings)").fetchall()}
    if "auto_connect_channel_id" not in columns:
        conn.execute("ALTER TABLE guild_settings ADD COLUMN auto_connect_channel_id TEXT")
    if "auto_connect_enabled" not in columns:
        conn.execute("ALTER TABLE guild_settings ADD COLUMN auto_connect_enabled INTEGER NOT NULL DEFAULT 0")

    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS replacement_dictionary (
            original TEXT PRIMARY KEY,
            replacement TEXT NOT NULL,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        )
        """
    )
    conn.execute(
        "INSERT OR REPLACE INTO meta(key, value) VALUES(?, ?)",
        ("db_format_version", str(DB_FORMAT_VERSION)),
    )


def _row_to_guild_settings(row) -> dict:
    return _normalize_guild_settings(
        {
            "allowed_channel": row["read_channel_id"],
            "speaker": row["speaker_key"],
            "speaker_name": row["speaker_name"],
            "style_name": row["style_name"],
            "message_limit": row["message_limit"],
            "auto_connect_channel_id": row["auto_connect_channel_id"],
            "auto_connect_enabled": bool(row["auto_connect_enabled"]),
        }
    )


def _load_guild_settings_from_db():
    global guild_settings
    guild_settings = {}
    try:
        with _connect_bot_db() as conn:
            _ensure_bot_db_schema(conn)
            rows = conn.execute("SELECT * FROM guild_settings").fetchall()
            for row in rows:
                guild_settings[str(row["guild_id"])] = _row_to_guild_settings(row)
    except Exception as e:
        print(f"bot.db 設定読み込み失敗: {e}")
        guild_settings = {}

    if guild_settings:
        first_key = sorted(guild_settings.keys())[0]
        _set_legacy_globals_from_settings(guild_settings[first_key])
    else:
        _set_legacy_globals_from_settings(_default_guild_settings())


def _save_guild_settings_to_db(guild_id, settings: dict):
    gid = _guild_id_text(guild_id)
    normalized = _normalize_guild_settings(settings)
    now = _now_iso()
    read_channel_id = normalized["allowed_channel"]
    with _connect_bot_db() as conn:
        _ensure_bot_db_schema(conn)
        conn.execute(
            """
            INSERT INTO guild_settings(
                guild_id, read_channel_id, backend, speaker_key, speaker_name,
                style_key, style_name, message_limit, auto_connect_channel_id,
                auto_connect_enabled, created_at, updated_at
            )
            VALUES(?, ?, 'aivis', ?, ?, NULL, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(guild_id) DO UPDATE SET
                read_channel_id=excluded.read_channel_id,
                backend=excluded.backend,
                speaker_key=excluded.speaker_key,
                speaker_name=excluded.speaker_name,
                style_key=excluded.style_key,
                style_name=excluded.style_name,
                message_limit=excluded.message_limit,
                auto_connect_channel_id=excluded.auto_connect_channel_id,
                auto_connect_enabled=excluded.auto_connect_enabled,
                updated_at=excluded.updated_at
            """,
            (
                gid,
                str(read_channel_id) if read_channel_id is not None else None,
                str(normalized["speaker"]),
                normalized["speaker_name"],
                normalized["style_name"],
                int(normalized["message_limit"]),
                str(normalized["auto_connect_channel_id"]) if normalized["auto_connect_channel_id"] is not None else None,
                1 if normalized["auto_connect_enabled"] else 0,
                now,
                now,
            ),
        )


def get_guild_settings(guild_id) -> dict:
    gid = _guild_id_text(guild_id)
    if gid not in guild_settings:
        guild_settings[gid] = _default_guild_settings()
    return guild_settings[gid]


def update_guild_settings(guild_id, **updates) -> dict:
    """SQLite commit成功後にだけメモリ設定を切り替える。"""
    if not bot_db_initialized:
        # bot.db を読み込めていない間は、デフォルトのメモリ設定で既存の設定を上書きしない。
        raise RuntimeError("bot.db が初期化できていないため、設定を保存しません")
    gid = _guild_id_text(guild_id)
    current = guild_settings.get(gid)
    settings = dict(current if current is not None else _default_guild_settings())
    settings.update(updates)
    settings = _normalize_guild_settings(settings)

    # DB保存に失敗した場合、例外を呼び出し元へ返し、既存キャッシュは変更しない。
    _save_guild_settings_to_db(gid, settings)
    guild_settings[gid] = settings
    _set_legacy_globals_from_settings(settings)
    return settings



def _copy_migrated_json(path: Path):
    if not path.exists():
        return
    migrated = path.with_name(f"{path.name}.migrated_{_json_timestamp()}")
    try:
        shutil.copy2(path, migrated)
        print(f"JSON移行済みコピー作成: {path.name} -> {migrated.name}")
        cleanup_json_auxiliary_files()
    except Exception as e:
        print(f"JSON移行済みコピー作成失敗: {path.name} ({e})")


def _migrate_settings_json_to_db_if_possible():
    if not SETTINGS_FILE.exists():
        return

    guilds = list(getattr(bot, "guilds", []) or [])
    if len(guilds) != 1:
        print(
            "settings.json の自動移行をスキップしました。"
            f"Bot所属サーバー数が {len(guilds)} 件のため、各サーバーで /set_read_channel 等を再設定してください。"
        )
        return

    data = load_json_safe(SETTINGS_FILE, {"allowed_channel": None})
    if not isinstance(data, dict):
        print("settings.json の形式が不正なため、自動移行をスキップしました。")
        return

    guild_id = guilds[0].id
    settings = _normalize_guild_settings(data)
    guild_settings[_guild_id_text(guild_id)] = settings
    _save_guild_settings_to_db(guild_id, settings)
    _set_legacy_globals_from_settings(settings)
    _copy_migrated_json(SETTINGS_FILE)
    print(f"settings.json を bot.db へ移行しました: guild_id={guild_id}")


def _load_replacement_map_from_db():
    global replacement_map
    replacement_map = {}
    try:
        with _connect_bot_db() as conn:
            _ensure_bot_db_schema(conn)
            rows = conn.execute(
                "SELECT original, replacement FROM replacement_dictionary ORDER BY original"
            ).fetchall()
            replacement_map = _filter_replacement_pairs(
                {row["original"]: row["replacement"] for row in rows},
                source_name="bot.db replacement_dictionary",
            )
    except Exception as e:
        print(f"bot.db 読み替え辞書読み込み失敗: {e}")
        replacement_map = {}


def _save_replacement_map_to_db():
    now = _now_iso()
    with _connect_bot_db() as conn:
        _ensure_bot_db_schema(conn)
        conn.execute("DELETE FROM replacement_dictionary")
        conn.executemany(
            """
            INSERT INTO replacement_dictionary(original, replacement, created_at, updated_at)
            VALUES(?, ?, ?, ?)
            """,
            [(str(k), str(v), now, now) for k, v in replacement_map.items()],
        )


def _migrate_replacement_json_to_db_if_possible():
    global replacement_map
    if not REPLACEMENT_FILE.exists():
        replacement_map = {}
        _save_replacement_map_to_db()
        return

    data = load_json_safe(REPLACEMENT_FILE, {})
    replacement_map = _filter_replacement_pairs(data, source_name="replacement.json")
    _save_replacement_map_to_db()
    _copy_migrated_json(REPLACEMENT_FILE)
    print(f"replacement.json を bot.db へ移行しました: {len(replacement_map)}件")


def save_replacement_map() -> bool:
    """通常辞書を bot.db へ保存し、成功時のみ True を返す。"""
    if not bot_db_initialized:
        # 保存は「表を全削除してメモリの辞書を書き戻す」ため、読み込めていない(空の)メモリで保存すると既存の辞書が消える。
        print("読み替え辞書DB保存を中止: bot.db が初期化できていません（既存データを上書きしないため）")
        return False
    try:
        _save_replacement_map_to_db()
        return True
    except Exception as e:
        print(f"読み替え辞書DB保存失敗: {e}")
        return False



def initialize_sqlite_storage():
    """bot.db を初期化し、初回のみ旧JSONを移行する。"""
    global bot_db_initialized
    existed = BOT_DB_FILE.exists()
    try:
        with _connect_bot_db() as conn:
            _ensure_bot_db_schema(conn)
    except Exception as e:
        print(f"bot.db 初期化失敗: {e}")
        bot_db_initialized = False
        _set_legacy_globals_from_settings(_default_guild_settings())
        return

    if existed:
        # bot.db がある場合、JSONは読まない。SQLiteを正とする。
        _load_guild_settings_from_db()
        _load_replacement_map_from_db()
    else:
        _migrate_settings_json_to_db_if_possible()
        _migrate_replacement_json_to_db_if_possible()
        _load_guild_settings_from_db()
        _load_replacement_map_from_db()

    bot_db_initialized = True


# ========== Aivis 向け正規化（安定性重視） ==========
# 優先順位:
# 1) ユーザー辞書 (apply_replacement)
# 2) ここで 絵文字/記号/数式 を「読める日本語」に機械変換
# 3) 変換不能な記号・絵文字は黙って削除（Aivisに渡さない）
#
# ポリシー:
# - 文字・数字を含む通常文の記号は、既存どおり文脈を保ってEngineへ渡す
# - 記号だけの投稿は専用判定し、@/!/?だけを意味語へ変換して読む
# - 監査済みで単独発音できる28記号は、1文字だけの投稿に限りそのままEngineへ渡す
# - それ以外の記号だけの投稿は、クリック音などを避けるためEngineへ渡さずスキップする
# - 数字を含む表現は、Aivisが読める形に寄せる（2.0 -> 2点0、1+1=2 -> 1 プラス 1 イコール 2）
# - 絵文字削除時はスペース補完して単語の結合を防ぐ

# よく使う Unicode 絵文字だけ「意味語」に変換（追加はここに）
UNICODE_EMOJI_MAP = {
    "😀": "にこにこ",
    "😁": "にこにこ",
    "😂": "わらい",
    "🤣": "わらい",
    "😊": "にこにこ",
    "😍": "だいすき",
    "😘": "ちゅ",
    "👍": "いいね",
    "👎": "だめ",
    "🙏": "おねがい",
    "🙇": "ごめん",
    "🎉": "おめでとう",
    "🔥": "あつい",
    "😭": "かなしい",
    "😢": "かなしい",
}

# 記号だけの投稿で、Bot側から意味語へ変換する記号。
# 全角・半角を同一視し、同じ意味語の連続は1回へまとめる。
SYMBOL_ONLY_SPOKEN_MAP = {
    "@": "アットマーク",
    "＠": "アットマーク",
    "!": "びっくり",
    "！": "びっくり",
    "?": "はてな",
    "？": "はてな",
}

# AivisSpeech Engineへの85種監査で、単独でも発音できた28記号。
# 文脈依存の読みを壊さないため、Bot側では固定置換せず、
# 「記号1文字だけの投稿」に限ってそのままEngineへ渡す。
SYMBOL_ONLY_ENGINE_PASSTHROUGH = frozenset(
    {
        "〒", "©", "™", "℃", "℉", "∞", "√",
        "%", "％", "‰", "≠", "≤", "≦", "≥", "≧",
        "+", "＋", "±", "∓", "×", "÷", "=", "＝",
        "#", "＃", "&", "＆", "○",
    }
)

# Unicode上はLetter扱いだが、単独では発音可能なモーラにならない記号。
_SYMBOL_ONLY_NON_TEXT_CHARS = frozenset({"ー"})

# 数式・バージョン等でよく出る記号（Aivisが単体で読めない想定）
_DECIMAL_DOT_RE = re.compile(r"(?<=\d)\.(?=\d)")
_PLUS_BETWEEN_NUM_RE = re.compile(r"(?<=\d)\s*[+＋]\s*(?=\d)")
_EQUAL_BETWEEN_NUM_RE = re.compile(r"(?<=\d)\s*[=＝]\s*(?=\d)")
_HYPHEN_BETWEEN_NUM_RE = re.compile(r"(?<=\d)[-－](?=\d)")
_URL_RE = re.compile(r"https?://[^\s]+")
_URL_RUN_RE = re.compile(r"https?://[^\s]+(?:\s+https?://[^\s]+)+")

# 絵文字表示シーケンスの残骸をAivisSpeechへ渡さないための事前除去。
# - キーキャップ: #️⃣ / *️⃣ / 0️⃣～9️⃣（VS16なしの最小形も含む）
# - VS16付き表示: ©️ / ™️ / ℹ️ / ‼️ / ☀️ など
# 平文の©/™や監査済み28記号は維持する。
_KEYCAP_EMOJI_RE = re.compile(r"[#*0-9]\ufe0f?\u20e3")
_EMOJI_PRESENTATION_SEQUENCE_RE = re.compile(r"([\s\S])\ufe0f")
_VARIATION_SELECTOR_RE = re.compile(r"[\ufe00-\ufe0f\U000e0100-\U000e01ef]")
_EMOJI_SEQUENCE_RESIDUE_CHARS = frozenset({"\u200d", "\u20e3"})
_EMOJI_LIKE_TEXT_RE = re.compile(r"[ℹ]")

# AivisSpeech Engine保護用の文字種フィルタ。
# 文化圏の判定ではなく、日本語向けTTSに渡して事故りにくい文字だけ通す安全策。
UNSUPPORTED_SCRIPT_NOTICE = "対応していない文字種の文章が送信されました。"
UNSUPPORTED_SCRIPT_RATIO_THRESHOLD = 0.80


def _is_japanese_or_cjk_codepoint(cp: int) -> bool:
    return (
        0x3040 <= cp <= 0x309F   # Hiragana
        or 0x30A0 <= cp <= 0x30FF  # Katakana
        or 0x31F0 <= cp <= 0x31FF  # Katakana Phonetic Extensions
        or 0x3400 <= cp <= 0x4DBF  # CJK Extension A
        or 0x4E00 <= cp <= 0x9FFF  # CJK Unified Ideographs
        or 0xF900 <= cp <= 0xFAFF  # CJK Compatibility Ideographs
        or 0x20000 <= cp <= 0x2FA1F  # CJK Extensions / Compatibility Supplement
        or 0xFF66 <= cp <= 0xFF9F  # Halfwidth Katakana
    )


def _is_supported_script_char(ch: str) -> bool:
    """読み上げ本文として許容する文字種か判定する。記号類は別扱いで原則許可。"""
    cat = unicodedata.category(ch)
    if cat.startswith("C"):
        return False
    if cat[0] == "N":
        return True
    if cat[0] != "L":
        return True

    cp = ord(ch)
    if _is_japanese_or_cjk_codepoint(cp):
        return True

    name = unicodedata.name(ch, "")
    if "LATIN" in name:
        return True
    if "CJK" in name or "IDEOGRAPH" in name:
        return True
    if "HIRAGANA" in name or "KATAKANA" in name:
        return True

    return False


def _filter_unsupported_script_chars(text: str) -> str:
    """非対応文字種が大半なら通知文へ置換し、少量なら該当文字だけ削る。"""
    if not text:
        return ""

    effective_total = 0
    unsupported_total = 0
    unsupported_chars = set()

    for ch in text:
        cat = unicodedata.category(ch)
        if cat[0] in ("L", "N"):
            effective_total += 1
            if not _is_supported_script_char(ch):
                unsupported_total += 1
                unsupported_chars.add(ch)

    if effective_total and unsupported_total / effective_total >= UNSUPPORTED_SCRIPT_RATIO_THRESHOLD:
        return UNSUPPORTED_SCRIPT_NOTICE

    if not unsupported_chars:
        return text

    out = []
    prev_space = False
    for ch in text:
        if ch in unsupported_chars:
            if not prev_space:
                out.append(" ")
                prev_space = True
            continue
        if ch.isspace():
            if not prev_space:
                out.append(" ")
                prev_space = True
        else:
            out.append(ch)
            prev_space = False

    return re.sub(r"\s{2,}", " ", "".join(out)).strip()


def _is_probable_unicode_emoji(ch: str) -> bool:
    """汎用記号と区別するため、主な補助平面の絵文字範囲だけを判定する。"""
    cp = ord(ch)
    return 0x1F000 <= cp <= 0x1FAFF


def _is_japanese_text_char(ch: str) -> bool:
    """絵文字除去時に、日本語同士なら不要な空白を挟まないための判定。"""
    return _is_japanese_or_cjk_codepoint(ord(ch))


def _emoji_removal_separator(match: re.Match) -> str:
    """英数字の単語同士が結合する場合だけ、絵文字位置を空白へ置き換える。"""
    text = match.string
    left = text[match.start() - 1] if match.start() > 0 else ""
    right = text[match.end()] if match.end() < len(text) else ""

    if not left or not right:
        return ""

    left_is_text = unicodedata.category(left)[0] in ("L", "N")
    right_is_text = unicodedata.category(right)[0] in ("L", "N")
    if not (left_is_text and right_is_text):
        return ""

    if _is_japanese_text_char(left) and _is_japanese_text_char(right):
        return ""
    return " "


def _is_emoji_presentation_base(ch: str) -> bool:
    """VS16付きなら絵文字表示としてシーケンス全体を除去する基底文字か判定する。"""
    if not ch:
        return False
    if ch in UNICODE_EMOJI_MAP or ch in {"©", "™", "ℹ", "‼", "⁉", "〰", "〽"}:
        return True

    cp = ord(ch)
    return (
        0x2190 <= cp <= 0x21FF  # Arrows
        or 0x2300 <= cp <= 0x23FF  # Miscellaneous Technical
        or 0x25A0 <= cp <= 0x27BF  # Geometric Shapes / Misc Symbols / Dingbats
        or 0x2B00 <= cp <= 0x2BFF  # Miscellaneous Symbols and Arrows
        or cp in {0x3030, 0x303D, 0x3297, 0x3299}
    )


def _replace_emoji_presentation_sequence(match: re.Match) -> str:
    """通常文字+VS16は文字を残し、絵文字基底+VS16だけをシーケンス単位で除去する。"""
    base = match.group(1)
    if _is_emoji_presentation_base(base):
        return _emoji_removal_separator(match)
    return base


def _remove_problematic_emoji_sequences(text: str) -> str:
    """絵文字表示・キーキャップ・Variation Selector残骸を安全に除去する。

    - キーキャップと既知のBMP絵文字表示はシーケンス全体を除去する。
    - 通常文字に付いたVS15/VS16/補助平面VSは、通常文字を残してVSだけ除去する。
    - 補助平面の一般絵文字は既存の意味語/説明処理へ残す。
    """
    if not text:
        return ""

    text = _KEYCAP_EMOJI_RE.sub(_emoji_removal_separator, text)
    text = _EMOJI_PRESENTATION_SEQUENCE_RE.sub(_replace_emoji_presentation_sequence, text)
    text = _VARIATION_SELECTOR_RE.sub("", text)
    text = _EMOJI_LIKE_TEXT_RE.sub(_emoji_removal_separator, text)

    out = []
    for ch in text:
        if ch in _EMOJI_SEQUENCE_RESIDUE_CHARS:
            continue
        out.append(ch)
    return "".join(out)


def _normalize_symbol_only_message(text: str) -> tuple[bool, str]:
    """記号だけの投稿を安全に処理する。

    戻り値の第1要素がTrueなら、この関数の結果を確定値として使う。
    空文字は「Engineへ渡さずスキップ」を意味する。
    Falseなら通常文または既存の絵文字処理へ続行する。
    """
    compact = "".join(
        ch
        for ch in text
        if not ch.isspace() and ch not in ("\ufe0f", "\u200d")
    )
    if not compact:
        return False, ""

    # @/!/?だけなら、出現順を保ちつつ同じ意味語の連続を1回へ圧縮する。
    if all(ch in SYMBOL_ONLY_SPOKEN_MAP for ch in compact):
        words = []
        previous_word = None
        for ch in compact:
            word = SYMBOL_ONLY_SPOKEN_MAP[ch]
            if word != previous_word:
                words.append(word)
                previous_word = word
        return True, " ".join(words)

    # 監査済み28記号は、1文字だけの場合に限りEngineの自然な読みに任せる。
    if len(compact) == 1 and compact in SYMBOL_ONLY_ENGINE_PASSTHROUGH:
        return True, compact

    # 既知絵文字や主なUnicode絵文字は、従来の絵文字処理へ渡す。
    if any(ch in UNICODE_EMOJI_MAP or _is_probable_unicode_emoji(ch) for ch in compact):
        return False, ""

    # 文字・数字を含まず、句読点・記号・装飾だけならEngineへ渡さない。
    if all(
        unicodedata.category(ch)[0] in ("P", "S", "M")
        or ch in _SYMBOL_ONLY_NON_TEXT_CHARS
        for ch in compact
    ):
        return True, ""

    return False, ""


def _has_textual_content_excluding_emoji(text: str) -> bool:
    """文中絵文字を読むかどうか判定するため、絵文字/装飾/制御/記号以外の文字があるか見る。"""
    for ch in text:
        if ch in ("\ufe0f", "\u200d"):
            continue
        if ch in UNICODE_EMOJI_MAP:
            continue
        if ch.isspace():
            continue

        cat = unicodedata.category(ch)
        if cat.startswith("C") or cat in ("So", "Sk"):
            continue
        if ch in {"!", "?", ".", "。", "…", "+", "＋", "=", "＝"}:
            continue
        if cat[0] in ("L", "N"):
            return True

    return False


def normalize_for_aivis(text: str) -> str:
    if not text:
        return ""

    # 0) 絵文字表示シーケンスを先に除去し、VS16やU+20E3の残骸を残さない。
    t = _remove_problematic_emoji_sequences(text)
    if not t.strip():
        return ""

    # 1) 記号だけの投稿は、通常文と分けて安全な専用ルールで処理する。
    symbol_only_handled, symbol_only_result = _normalize_symbol_only_message(t)
    if symbol_only_handled:
        return symbol_only_result

    # 2) 数字を含む一般的な表現は、読める形に機械変換
    #    - 2.0 -> 2点0
    #    - 1+1=2 -> 1 プラス 1 イコール 2
    #    - 12-34 -> 12 34（ハイフンは読めない想定なので区切りへ）
    t = _DECIMAL_DOT_RE.sub("点", t)
    t = _PLUS_BETWEEN_NUM_RE.sub(" プラス ", t)
    t = _EQUAL_BETWEEN_NUM_RE.sub(" イコール ", t)
    t = _HYPHEN_BETWEEN_NUM_RE.sub(" ", t)

    # 3) Unicode絵文字/装飾記号処理
    #    - 絵文字だけの投稿: 既知絵文字は意味語へ、未知絵文字は短い説明へ
    #    - 本文+絵文字: 本文を優先し、絵文字は読まない
    has_textual_content = _has_textual_content_excluding_emoji(t)
    saw_unknown_symbol_or_emoji = False
    out = []
    prev_space = False

    for ch in t:
        # 絵文字でよく混ざる不可視
        if ch in ("\ufe0f", "\u200d"):
            continue

        # 絵文字マップにあれば意味語。ただし本文がある場合は本文優先で読まない。
        if ch in UNICODE_EMOJI_MAP:
            if has_textual_content:
                if not prev_space:
                    out.append(" ")
                    prev_space = True
                continue

            if not prev_space:
                out.append(" ")
            out.append(UNICODE_EMOJI_MAP[ch])
            out.append(" ")
            prev_space = True
            continue

        # ℃ はAivisSpeechが文中でも「度」として正常に扱えるため保持する。
        if ch == "℃":
            out.append(ch)
            prev_space = False
            continue

        cat = unicodedata.category(ch)

        # 制御文字・不可視文字はAivisに渡さない（改行などの空白は後段でスペース化する）
        if cat.startswith("C") and not ch.isspace():
            if not prev_space:
                out.append(" ")
                prev_space = True
            continue

        # 記号カテゴリ（So/Sk）は基本「絵文字・装飾」扱い。未知は削除（スペース補完）
        if cat in ("So", "Sk"):
            saw_unknown_symbol_or_emoji = True
            if not prev_space:
                out.append(" ")
                prev_space = True
            continue

        # Aivisが単体で読めない記号（残っていたら削除）
        if ch in {"+", "＋", "=", "＝"}:
            if not prev_space:
                out.append(" ")
                prev_space = True
            continue

        # 文中の ! ? は削除せず、そのまま残す（Aivisのトーン変換に使わせる）
        # ※ 記号のみ投稿（全角・半角の @ / ! / ?）は上で意味語へ変換済み
        if ch in {"!", "?"}:
            out.append(ch)
            prev_space = False
            continue

        # それ以外はそのまま
        if ch.isspace():
            if not prev_space:
                out.append(" ")
                prev_space = True
        else:
            out.append(ch)
            prev_space = False

    t2 = "".join(out)

    # 4) 空白正規化
    t2 = re.sub(r"\s{2,}", " ", t2).strip()

    if not t2 and saw_unknown_symbol_or_emoji and not has_textual_content:
        return "絵文字が送信されました。"

    # 5) 日本語向けTTSで事故りやすい文字種を最終段で抑制する。
    final_text = _filter_unsupported_script_chars(t2)

    # 6) 制御文字・絵文字の除去後に記号だけが残る境界ケースを、
    #    完成した文字列でもう一度だけ安全判定する。
    symbol_only_handled, symbol_only_result = _normalize_symbol_only_message(final_text)
    if symbol_only_handled:
        return symbol_only_result
    return final_text


# ========== メッセージ処理 ==========
def truncate_message(message: str, max_length: int | None = None) -> str:
    if max_length is None:
        max_length = current_message_limit
    return message[:max_length] + " 以下略" if len(message) > max_length else message

async def sanitize_message_content(message):
    content = message.content or ""

    # カスタム絵文字 <a?:name:id> は name を読む（idは捨てる）
    content = re.sub(r"<a?:([A-Za-z0-9_]+):\d+>", lambda m: f" {m.group(1)} ", content)

    for user in getattr(message, "mentions", []):
        content = content.replace(f"<@{user.id}>", user.display_name)
        content = content.replace(f"<@!{user.id}>", user.display_name)

    for role in getattr(message, "role_mentions", []):
        content = content.replace(f"<@&{role.id}>", f"@{role.name}")

    for ch_id in re.findall(r"<#(\d+)>", content):
        ch = message.guild.get_channel(int(ch_id))
        if ch:
            content = content.replace(f"<#{ch_id}>", f"#{ch.name}")

    urls = _URL_RE.findall(content)
    if urls:
        content_without_urls = _URL_RE.sub("", content).strip()
        if not content_without_urls:
            return f"リンクが{len(urls)}件送信されました。"

        def _replace_url_run(match):
            run_urls = _URL_RE.findall(match.group(0))
            if len(run_urls) >= 2:
                return f" リンクが{len(run_urls)}件送信されました。 "
            return "リンク"

        # 本文中では、連続URLだけ件数にまとめ、単発URLは「リンク」にする。
        content = _URL_RUN_RE.sub(_replace_url_run, content)
        content = _URL_RE.sub("リンク", content)
        content = re.sub(r"\s{2,}", " ", content)

    return content.strip()


def split_text_for_aivis(text: str) -> list[str]:
    """Aivis生成前の分割。改行では分割せず、「。」のみを基本区切りにする。

    - 単独の「。」は区切りとして削除
    - 連続する「。。」「。。。」はトーン用として直前文に残す
    - 記号だけの分割片はスキップ
    """
    if not text:
        return []

    segments = []
    current = []
    i = 0
    n = len(text)

    while i < n:
        ch = text[i]
        if ch == "。":
            j = i
            while j < n and text[j] == "。":
                j += 1
            run = text[i:j]

            if len(run) == 1:
                segment = "".join(current).strip()
                if segment:
                    segments.append(segment)
                current = []
            else:
                current.append(run)
                segment = "".join(current).strip()
                if segment:
                    segments.append(segment)
                current = []
            i = j
            continue

        current.append(ch)
        i += 1

    tail = "".join(current).strip()
    if tail:
        segments.append(tail)

    cleaned = []
    for seg in segments:
        # メッセージ全体の正規化後でも、文分割によって記号だけの断片が新しく生じる。
        # 各断片へfinalguardを再適用し、意味語への変換または安全なスキップを確定する。
        symbol_only_handled, symbol_only_result = _normalize_symbol_only_message(seg)
        if symbol_only_handled:
            if symbol_only_result:
                cleaned.append(symbol_only_result)
            continue
        if re.fullmatch(r"[\s.。…!?]+", seg):
            continue
        cleaned.append(seg)
    return cleaned


def compress_tts_segments(segments: list[str], max_segments: int = MAX_TTS_SEGMENTS_PER_MESSAGE) -> list[str]:
    """本文を欠落させず、Engine呼び出し数だけを上限以下へ圧縮する。

    50件以下は完全互換。超過時は隣接セグメントを元順序のまま「。」で結合し、
    ほぼ均等な max_segments 個以下のグループへまとめる。
    """
    if max_segments <= 0:
        raise ValueError("max_segments must be positive")
    if len(segments) <= max_segments:
        return list(segments)

    total = len(segments)
    grouped = []
    for i in range(max_segments):
        start = (i * total) // max_segments
        end = ((i + 1) * total) // max_segments
        group = [seg for seg in segments[start:end] if seg]
        if group:
            grouped.append("。".join(group))
    return grouped


def classify_attachment_file(filename: str) -> str:
    """ファイル名は読まず、拡張子から種類だけを返す。"""
    suffix = Path(filename).suffix.lower()
    if suffix in {".txt", ".md", ".csv", ".json"}:
        return "テキストファイル"
    if suffix == ".pdf":
        return "PDFファイル"
    if suffix in {".zip", ".7z", ".rar"}:
        return "圧縮ファイル"
    if suffix in {".docx", ".xlsx", ".pptx"}:
        return "Officeファイル"
    return "ファイル"


# ========== 一時ファイルクリーンアップ ==========
def pop_queue_head_if_match(guild_id, message_id) -> bool:
    """キュー先頭が指定message_idの場合だけpopする。別メッセージの誤削除防止用。"""
    q = message_queue.get(guild_id)
    if q and q[0][0] == message_id:
        q.pop(0)
        return True
    return False


def _is_guild_playback_busy(guild_id) -> bool:
    """生成中/再生中ならTrue。新規メッセージが同時生成へ走るのを避ける。"""
    return guild_id in generating_messages or guild_id in current_playing


def _temp_delete_key(path) -> str | None:
    try:
        return str(Path(path).resolve())
    except Exception:
        return None


def _is_safe_temp_wav(path) -> bool:
    """tmp/temp_*.wav 以外を誤削除しないための安全確認。"""
    try:
        p = Path(path).resolve()
        return p.parent == TMP_DIR.resolve() and p.name.startswith("temp_") and p.suffix.lower() == ".wav"
    except Exception:
        return False


def _delete_temp_file_once(path) -> bool:
    """一時wavを1回だけ削除する。成功/存在なしなら True。"""
    p = Path(path)
    if not _is_safe_temp_wav(p):
        print(f"一時ファイル削除スキップ: 安全対象外 {p}")
        return False
    try:
        p.unlink()
        pending_temp_deletes.discard(str(p))
        return True
    except FileNotFoundError:
        pending_temp_deletes.discard(str(p))
        return True
    except PermissionError:
        return False
    except OSError:
        return False
    except Exception as e:
        print(f"一時ファイル削除中に想定外エラー: {p} ({e})")
        return False


def _wait_process_blocking(process, timeout: float) -> bool:
    """FFmpegの終了待ち。イベントループを止めないよう asyncio.to_thread から呼ぶ。"""
    if process is None:
        return True
    try:
        if process.poll() is None:
            process.wait(timeout=timeout)
        return True
    except subprocess.TimeoutExpired:
        return False
    except Exception as e:
        print(f"FFmpeg終了待ち中にエラー: {e}")
        return False


async def safe_delete_temp_file(path, *, process=None, reason: str = "") -> bool:
    """FFmpegが握っている可能性を考慮して、一時wavを遅延削除する。

    - このBotが起動した FFmpegPCMAudio の process が分かる場合は終了を待つ
    - 終了後もWindowsのハンドル解放待ちとして少し待つ
    - 失敗した場合は段階的に後回しで再試行する
    """
    p = Path(path)
    if not _is_safe_temp_wav(p):
        print(f"一時ファイル削除スキップ: 安全対象外 {p}")
        return False

    key = _temp_delete_key(p)
    if key:
        active_temp_deletes.add(key)

    try:
        if process is not None:
            ended = await asyncio.to_thread(_wait_process_blocking, process, 90)
            if not ended:
                print(f"FFmpeg終了待ちタイムアウト: {p.name} / 削除は後続リトライへ回します。")
            # FFmpeg終了直後でもWindowsがファイルを掴んでいることがあるため、少し待つ
            await asyncio.sleep(3)
        else:
            # process不明時も即削除せず、短く待ってから消す
            await asyncio.sleep(1)

        # 初回〜短期リトライ。ログを増やし過ぎないよう、失敗ごとには出さない。
        for delay in (0, 1, 3, 10, 30):
            if delay:
                await asyncio.sleep(delay)
            if _delete_temp_file_once(p):
                return True

        pending_temp_deletes.add(str(p))
        label = f" ({reason})" if reason else ""
        print(f"一時ファイル削除を保留しました{label}: {p.name} / 後で再試行します。")

        # 長いwavやWindows側ロック残り対策。タスクとして後続で静かに再試行する。
        for delay in (300, 3600):
            await asyncio.sleep(delay)
            if _delete_temp_file_once(p):
                print(f"保留一時ファイルを削除しました: {p.name}")
                return True

        print(f"一時ファイル削除を次回起動/終了時cleanupへ持ち越します: {p.name}")
        return False
    finally:
        if key:
            active_temp_deletes.discard(key)


def schedule_temp_file_delete(path, *, process=None, reason: str = ""):
    """一時wav削除をイベントループ上で予約する。"""
    if not path:
        return
    p = Path(path)
    if not _is_safe_temp_wav(p):
        print(f"一時ファイル削除予約スキップ: 安全対象外 {p}")
        return

    key = _temp_delete_key(p)
    if key and key in active_temp_deletes:
        return

    try:
        loop = bot.loop
        if loop and loop.is_running():
            if key:
                active_temp_deletes.add(key)
            loop.create_task(safe_delete_temp_file(p, process=process, reason=reason))
            return
    except Exception:
        if key:
            active_temp_deletes.discard(key)

    # 起動前/終了時などイベントループが使えない場面の保険
    if not _delete_temp_file_once(p):
        pending_temp_deletes.add(str(p))
        print(f"一時ファイル削除を保留しました: {p.name}")


def cleanup_temp_files():
    # tmpフォルダ配下の一時ファイルのみ削除（巻き添え防止）
    for f in TMP_DIR.glob("temp_*.wav"):
        key = _temp_delete_key(f)
        if key and key in active_temp_deletes:
            # 既にFFmpeg終了待ちつき削除タスクが担当しているため、ここでは触らない。
            continue
        if _delete_temp_file_once(f):
            print(f"クリーンアップ: {f} 削除済み")
        else:
            pending_temp_deletes.add(str(f))
            print(f"クリーンアップ保留: {f} は使用中の可能性があります。")


def cleanup_guild_playback_state(guild_id, temp_file=None):
    """VC消失時などに、ギルド単位の再生状態と生成済み一時wavを掃除する。"""
    in_voice.pop(guild_id, None)
    message_queue.pop(guild_id, None)
    generating_messages.pop(guild_id, None)

    playing = current_playing.pop(guild_id, None)
    playing_temp = playing.get("temp_file") if isinstance(playing, dict) else None
    playing_process = playing.get("process") if isinstance(playing, dict) else None

    if temp_file:
        process = playing_process if playing_temp and Path(playing_temp) == Path(temp_file) else None
        schedule_temp_file_delete(temp_file, process=process, reason="guild_cleanup")
    elif playing_temp:
        schedule_temp_file_delete(playing_temp, process=playing_process, reason="guild_cleanup")


def mark_synthesis_success(guild_id: int):
    """音声生成が正常完了したら、継続障害状態だけを解除する。

    最終通知時刻は残し、復旧直後の再失敗による通知連投を30分間抑制する。
    """
    state = synthesis_failure_notice_state.get(guild_id)
    if not state:
        return
    state["active"] = False
    state["notice_sent_for_active_failure"] = False


async def send_synthesis_failure_notice_if_needed(guild_id, error_text: str | None = None):
    """同一障害中は1回、復旧後も30分以内は再通知しない。"""
    if error_text:
        # ここにも、投稿の文章がURLの形で入ることがある(Discordへ送る案内には入れない)。
        print(f"音声生成失敗詳細: {error_text}")

    now = time.monotonic()
    state = synthesis_failure_notice_state.setdefault(
        guild_id,
        {
            "active": False,
            "notice_sent_for_active_failure": False,
            "last_notice_monotonic": None,
        },
    )

    if not state["active"]:
        state["active"] = True
        state["notice_sent_for_active_failure"] = False

    if state["notice_sent_for_active_failure"]:
        return

    last_notice = state["last_notice_monotonic"]
    if (
        last_notice is not None
        and now - last_notice < SYNTHESIS_FAILURE_NOTICE_COOLDOWN_SECONDS
    ):
        return

    # 通知送信に失敗しても同一障害で連投しない。詳細は標準出力へ残す。
    state["notice_sent_for_active_failure"] = True
    state["last_notice_monotonic"] = now

    settings = get_guild_settings(guild_id)
    read_channel_id = settings.get("allowed_channel")
    if read_channel_id is None:
        return

    try:
        channel = bot.get_channel(int(read_channel_id))
        if channel is None:
            return
        if getattr(getattr(channel, "guild", None), "id", None) != guild_id:
            return

        await channel.send(
            "読み上げの音声を作れませんでした。\n"
            "AivisSpeechが一時的に応答できなかったか、\n"
            "読み上げできない文字が含まれていた可能性があります。"
        )
    except Exception as e:
        print(f"音声生成失敗通知の送信に失敗: {e}")


async def send_generation_limit_notice(guild_id: int):
    """辞書展開などで生成量が安全上限を超えた投稿をスキップしたことを案内する。"""
    settings = get_guild_settings(guild_id)
    read_channel_id = settings.get("allowed_channel")
    if read_channel_id is None:
        return

    try:
        channel = bot.get_channel(int(read_channel_id))
        if channel is None:
            return
        if getattr(getattr(channel, "guild", None), "id", None) != guild_id:
            return
        await channel.send(
            "この投稿は読み上げできませんでした。"
            "時間をおいてもう一度お試しください。"
        )
    except Exception as e:
        print(f"生成上限超過通知の送信に失敗: guild={guild_id} ({e})")


# ========== VC接続状態モデル ==========
VOICE_STATE_CONNECTED = "CONNECTED"
VOICE_STATE_RECONNECTING = "RECONNECTING"
VOICE_STATE_DISCONNECTED = "DISCONNECTED"


def _get_guild_object(guild_id):
    try:
        guild = bot.get_guild(int(guild_id))
        if guild is not None:
            return guild
    except Exception:
        guild = None
    vc = in_voice.get(guild_id)
    return getattr(vc, "guild", None)


def get_guild_voice_connection_state(guild: discord.Guild) -> str:
    """一時再接続を完全切断と誤認しないための3状態判定。"""
    if guild is None:
        return VOICE_STATE_DISCONNECTED

    guild_id = getattr(guild, "id", None)
    # Bot自身のvoice_state_updateで channel=None を受けた後は、
    # staleなVoiceClient.channelが一瞬残っていても実切断を優先する。
    if guild_id in confirmed_voice_disconnected_guilds:
        return VOICE_STATE_DISCONNECTED

    # guild.voice_client と Bot自身のDiscord voice stateだけをauthorityとする。
    # in_voiceは互換キャッシュであり、staleな値から接続状態を復元してはいけない。
    vc = getattr(guild, "voice_client", None)

    if vc is not None:
        try:
            connected = bool(vc.is_connected())
        except Exception:
            connected = False
        if connected:
            return VOICE_STATE_CONNECTED

    # discord.py が再接続中の間は is_connected() が False でも、
    # VoiceClient.channel またはBot自身のDiscord voice stateが残る。
    if vc is not None and getattr(vc, "channel", None) is not None:
        return VOICE_STATE_RECONNECTING
    if _get_bot_voice_channel(guild) is not None:
        return VOICE_STATE_RECONNECTING
    return VOICE_STATE_DISCONNECTED


def _sync_in_voice_cache(guild: discord.Guild):
    """in_voiceは互換キャッシュに限定し、接続判定のauthorityにはしない。"""
    guild_id = guild.id
    state = get_guild_voice_connection_state(guild)
    vc = getattr(guild, "voice_client", None)
    if state in (VOICE_STATE_CONNECTED, VOICE_STATE_RECONNECTING) and vc is not None:
        in_voice[guild_id] = vc
    elif state == VOICE_STATE_DISCONNECTED:
        in_voice.pop(guild_id, None)
    return state


def _get_voice_connection_lock(guild_id):
    lock = voice_connection_locks.get(guild_id)
    if lock is None:
        lock = asyncio.Lock()
        voice_connection_locks[guild_id] = lock
    return lock


async def _wait_for_guild_voice_ready(guild_id, poll_seconds: float = 0.5):
    """RECONNECTING中はキューを保持して、既存VoiceClientの復旧を待つ。"""
    while not bot.is_closed():
        if guild_id in disconnecting_guilds:
            return None
        guild = _get_guild_object(guild_id)
        if guild is None:
            return None
        state = _sync_in_voice_cache(guild)
        if state == VOICE_STATE_CONNECTED:
            return getattr(guild, "voice_client", None) or in_voice.get(guild_id)
        if state == VOICE_STATE_DISCONNECTED:
            return None
        await asyncio.sleep(poll_seconds)
    return None


# ========== 再生処理 ==========
def request_queue_consumer(guild_id):
    """同一guildで最大1本だけキューconsumerを起動する。"""
    existing = queue_consumer_tasks.get(guild_id)
    if existing is not None and not existing.done():
        return existing

    task = asyncio.create_task(_queue_consumer_runner(guild_id), name=f"tts-consumer-{guild_id}")
    queue_consumer_tasks[guild_id] = task
    return task


async def _queue_consumer_runner(guild_id):
    """再生開始までを直列化し、スキップ/失敗後は同じconsumerで次項目へ進む。"""
    current_task = asyncio.current_task()
    try:
        while True:
            if _is_guild_playback_busy(guild_id):
                return
            if not message_queue.get(guild_id):
                return

            guild = _get_guild_object(guild_id)
            if guild is None:
                return
            state = _sync_in_voice_cache(guild)
            if state == VOICE_STATE_DISCONNECTED:
                cleanup_guild_playback_state(guild_id)
                await update_bot_presence()
                return
            if state == VOICE_STATE_RECONNECTING:
                vc = await _wait_for_guild_voice_ready(guild_id)
                if vc is None:
                    if get_guild_voice_connection_state(guild) == VOICE_STATE_DISCONNECTED:
                        cleanup_guild_playback_state(guild_id)
                        await update_bot_presence()
                    return
                # 待機中に /skip / /skip_queue で空になり得る。
                if not message_queue.get(guild_id):
                    return

            before_head = message_queue[guild_id][0][0]
            await _play_next_in_queue_once(guild_id)

            # 生成または再生を開始できた場合は、完了コールバックに次回起動を任せる。
            if _is_guild_playback_busy(guild_id):
                return
            if not message_queue.get(guild_id):
                return

            # 先頭が変化していれば、同じconsumerで次項目を処理する。
            after_head = message_queue[guild_id][0][0]
            if after_head != before_head:
                continue

            # 先頭が変わらずbusyでもない状態は想定外。CPUスピンを避けて停止する。
            print(f"キューconsumer停止: 進捗なし guild={guild_id} message_id={after_head}")
            return
    finally:
        if queue_consumer_tasks.get(guild_id) is current_task:
            queue_consumer_tasks.pop(guild_id, None)


async def play_next_in_queue(guild_id):
    """互換入口。すべての開始要求をギルド単位の単一consumerへ集約する。"""
    task = request_queue_consumer(guild_id)
    if task is not asyncio.current_task():
        await asyncio.shield(task)


def _slow_first_read_line(since_created: float, since_play: float, idle_before: float | None) -> str:
    """音声を流す準備が遅かったときの1行。投稿の文章、名前、ファイルの場所は入れない。"""
    previous = "前回の再生なし" if idle_before is None else f"前回の再生終了から {idle_before / 60:.1f} 分"
    return f"[再生準備が遅い] ffmpeg 作成から最初の読み出しまで {since_created:.2f} 秒、vc.play から {since_play:.2f} 秒、{previous}"


def _watch_first_read(source, created_at: float, previous_end: float | None) -> dict:
    """source の最初の read() が返るまでの時間を測り、SLOW_FIRST_READ_SECONDS 以上なら1行だけ記録する。

    読み出した音声には触れない。測るのは最初の1回だけで、2回目からは元の read() がそのまま呼ばれる。
    測定や記録に失敗しても、例外は出さず、再生を続ける。
    戻り値の play_called_at は、呼び出し側が、vc.play() を呼ぶ直前の時刻に書き換える。
    """
    timing = {"play_called_at": created_at}
    try:
        # 弱参照にする。強い参照だと循環参照になり、再生を始められなかったときに、source の破棄(ffmpeg の終了)が遅れる。
        source_ref = weakref.ref(source)

        def first_read():
            current = source_ref()
            current.__dict__.pop("read", None)  # 次からは元の read() を直接使う
            data = current.read()
            try:
                now = time.monotonic()
                if now - created_at >= SLOW_FIRST_READ_SECONDS:
                    idle_before = None if previous_end is None else created_at - previous_end
                    print(_slow_first_read_line(now - created_at, now - timing["play_called_at"], idle_before))
            except Exception:
                pass
            return data

        source.read = first_read
    except Exception:
        pass
    return timing


async def _play_next_in_queue_once(guild_id):
    if guild_id not in message_queue or not message_queue[guild_id]:
        return

    guild = _get_guild_object(guild_id)
    if guild is None:
        return
    state = _sync_in_voice_cache(guild)
    if state == VOICE_STATE_DISCONNECTED:
        cleanup_guild_playback_state(guild_id)
        await update_bot_presence()
        return
    vc = getattr(guild, "voice_client", None) or in_voice.get(guild_id)
    if state == VOICE_STATE_RECONNECTING:
        vc = await _wait_for_guild_voice_ready(guild_id)
        if vc is None:
            if get_guild_voice_connection_state(guild) == VOICE_STATE_DISCONNECTED:
                cleanup_guild_playback_state(guild_id)
                await update_bot_presence()
            return
        # 待機中に最後の1件がskipされる場合がある。
        if not message_queue.get(guild_id):
            return

    queue_item = message_queue[guild_id][0]
    message_id = queue_item[0]
    sanitized_message = queue_item[1]
    attachment_summary = queue_item[2] if len(queue_item) >= 3 else ""

    settings = get_guild_settings(guild_id)
    message_limit = settings.get("message_limit", DEFAULT_MESSAGE_LIMIT)

    # 辞書置換で本文が極端に膨張しても、正規化やAivisSpeechへ巨大入力を渡さない。
    replaced_message = apply_replacement(sanitized_message)
    replaced_message = truncate_message(replaced_message, message_limit)
    normalized_message = normalize_for_aivis(replaced_message)
    normalized_message = truncate_message(normalized_message, message_limit) if normalized_message else ""

    # 添付説明はユーザー辞書の対象外として、本文の再制限後に結合する。
    if normalized_message and attachment_summary:
        final_message = normalized_message + " " + attachment_summary
    elif normalized_message:
        final_message = normalized_message
    else:
        final_message = attachment_summary

    # 変換後に空になったらスキップ（詰まらないように次へ）
    if not final_message:
        pop_queue_head_if_match(guild_id, message_id)
        return

    segments = split_text_for_aivis(final_message)
    if not segments:
        pop_queue_head_if_match(guild_id, message_id)
        return

    original_segment_count = len(segments)
    segments = compress_tts_segments(segments, MAX_TTS_SEGMENTS_PER_MESSAGE)
    if original_segment_count > MAX_TTS_SEGMENTS_PER_MESSAGE:
        print(
            "音声生成セグメント圧縮: "
            f"guild={guild_id} message_id={message_id} "
            f"segments={original_segment_count}->{len(segments)} limit={MAX_TTS_SEGMENTS_PER_MESSAGE}"
        )
    if len(segments) > MAX_TTS_SEGMENTS_PER_MESSAGE:
        # compress_tts_segments 自体の不変条件違反だけを内部異常として扱う。
        print(f"音声生成セグメント圧縮失敗: guild={guild_id} message_id={message_id}")
        await send_generation_limit_notice(guild_id)
        pop_queue_head_if_match(guild_id, message_id)
        return

    temp_file = str(TMP_DIR / f"temp_{message_id}.wav")
    speaker_snapshot = str(settings.get("speaker", DEFAULT_SPEAKER))
    try:
        generating_messages[guild_id] = message_id
        try:
            ok = await asyncio.to_thread(adapter.save_voice_segments, segments, temp_file, speaker_snapshot)
        finally:
            if generating_messages.get(guild_id) == message_id:
                generating_messages.pop(guild_id, None)

        # 生成中に /skip などでキュー先頭が変わった場合、生成済み音声を再生しない
        q_after_generation = message_queue.get(guild_id)
        if (not q_after_generation) or q_after_generation[0][0] != message_id:
            schedule_temp_file_delete(temp_file, reason="skipped_after_generation")

            return

        if not ok:
            # 音声生成に失敗した場合は詰まらないように次へ。通知は障害状態と30分クールダウンで抑制する。
            await send_synthesis_failure_notice_if_needed(guild_id, getattr(adapter, "last_error", None))
            schedule_temp_file_delete(temp_file, reason="synthesis_failed")
            pop_queue_head_if_match(guild_id, message_id)
            return

        # 生成された音声ファイルの存在/サイズチェック（環境依存の書き込み失敗対策）
        try:
            p = Path(temp_file)
            if (not p.exists()) or p.stat().st_size <= 0:
                print("音声ファイルが作成されていない/空です。スキップします。")
                await send_synthesis_failure_notice_if_needed(
                    guild_id,
                    "音声ファイルが作成されていないか、空でした。",
                )
                # 詰まらないように次へ
                schedule_temp_file_delete(temp_file, reason="empty_audio_file")
                pop_queue_head_if_match(guild_id, message_id)
                return
        except Exception as e:
            print(f"音声ファイル確認中にエラー: {e}")
            await send_synthesis_failure_notice_if_needed(
                guild_id,
                f"音声ファイル確認中にエラー: {e}",
            )
            schedule_temp_file_delete(temp_file, reason="audio_file_check_error")
            pop_queue_head_if_match(guild_id, message_id)
            return

        # 正常な音声ファイル生成を復旧判定とする。再生失敗は別系統なのでここでは扱わない。
        mark_synthesis_success(guild_id)

        # 生成中にDiscord Voiceが一時再接続へ入っても、キューと生成済みWAVを破棄しない。
        state = _sync_in_voice_cache(guild)
        if state == VOICE_STATE_RECONNECTING:
            vc = await _wait_for_guild_voice_ready(guild_id)
            if vc is None:
                schedule_temp_file_delete(temp_file, reason="voice_disconnected_after_generation")
                if get_guild_voice_connection_state(guild) == VOICE_STATE_DISCONNECTED:
                    cleanup_guild_playback_state(guild_id)
                    await update_bot_presence()
                return
        elif state == VOICE_STATE_DISCONNECTED:
            schedule_temp_file_delete(temp_file, reason="voice_disconnected_after_generation")
            cleanup_guild_playback_state(guild_id)
            await update_bot_presence()
            return
        else:
            vc = getattr(guild, "voice_client", None)

        # 再接続待機中に /skip / /skip_queue された音声を復旧後に再生しない。
        q_before_play = message_queue.get(guild_id)
        if (not q_before_play) or q_before_play[0][0] != message_id:
            schedule_temp_file_delete(temp_file, reason="skipped_while_waiting_for_voice")
            return

        ffmpeg_created_at = time.monotonic()
        source = FFmpegPCMAudio(temp_file, before_options="-nostdin")
        first_read_timing = _watch_first_read(source, ffmpeg_created_at, last_playback_end_monotonic)
        ffmpeg_process = getattr(source, "_process", None)
        current_playing[guild_id] = {
            "message_id": message_id,
            "temp_file": temp_file,
            "process": ffmpeg_process,
        }

        def after_playing(error):
            global last_playback_end_monotonic
            last_playback_end_monotonic = time.monotonic()

            # このコールバックは別スレッドから呼ばれる可能性があるため、
            # 共有状態（message_queue など）の操作はイベントループ側に寄せる
            async def _cleanup_and_continue():
                try:
                    if error:
                        print(f"再生エラー: {error}")
                finally:
                    playing = current_playing.get(guild_id)
                    if isinstance(playing, dict) and playing.get("message_id") == message_id:
                        current_playing.pop(guild_id, None)

                    # Windowsではskip直後にFFmpegがwavを掴んでいることがあるため、
                    # 直接unlinkせず、FFmpeg終了待ちつきの遅延削除へ回す。
                    schedule_temp_file_delete(temp_file, process=ffmpeg_process, reason="after_playing")

                    # 先頭要素を安全に削除。新しいキューを誤ってpopしないようmessage_idを確認する。
                    pop_queue_head_if_match(guild_id, message_id)

                    await play_next_in_queue(guild_id)

            if bot.loop.is_running():
                future = asyncio.run_coroutine_threadsafe(_cleanup_and_continue(), bot.loop)

                def _log_future_error(fut):
                    try:
                        fut.result()
                    except Exception as e:
                        print(f"再生後処理エラー: {e}")

                future.add_done_callback(_log_future_error)

        try:
            first_read_timing["play_called_at"] = time.monotonic()
            vc.play(source, after=after_playing)
        except Exception:
            current_playing.pop(guild_id, None)
            schedule_temp_file_delete(temp_file, process=ffmpeg_process, reason="play_failed")
            raise

    except Exception as e:
        print(f"音声再生エラー: {e}")
        current_playing.pop(guild_id, None)
        schedule_temp_file_delete(temp_file, reason="play_next_exception")
        pop_queue_head_if_match(guild_id, message_id)
        return



# ========== Botステータス表示 ==========
def _format_latency_seconds(value) -> str:
    """秒単位のlatencyを xxxms / 測定中 に整形する。"""
    if value is None or not isinstance(value, (int, float)) or not math.isfinite(value) or value < 0:
        return "測定中"
    return f"{int(round(value * 1000))}ms"


def _format_gateway_ping() -> str:
    """Discord Gatewayのheartbeat latency。VC未接続でも取得可能。"""
    return _format_latency_seconds(getattr(bot, "latency", None))


def _get_active_voice_client():
    """単一サーバー運用前提で、接続中のVoiceClientを1つ返す。"""
    for vc in getattr(bot, "voice_clients", []):
        try:
            if vc and vc.is_connected():
                return vc
        except Exception:
            pass
    return None


def _format_vc_ping(vc=None) -> str:
    """Discord Voice WebSocket系のlatency。接続直後など取れない場合は測定中。"""
    if vc is None:
        vc = _get_active_voice_client()
    if vc is None:
        return "測定中"

    latency = getattr(vc, "average_latency", None)
    if latency is None or not isinstance(latency, (int, float)) or not math.isfinite(latency) or latency < 0:
        latency = getattr(vc, "latency", None)
    return _format_latency_seconds(latency)


def _build_presence_text() -> str:
    gateway = _format_gateway_ping()
    vc = _get_active_voice_client()
    if vc is None:
        return f"Gateway {gateway}"
    return f"VC {_format_vc_ping(vc)} / Gateway {gateway}"


async def update_bot_presence(force: bool = False):
    """Botステータスを更新する。同じ内容ならDiscordへ更新を投げない。"""
    global last_presence_text
    text = _build_presence_text()
    if (not force) and text == last_presence_text:
        return

    try:
        await bot.change_presence(activity=discord.Game(name=text))
        last_presence_text = text
    except Exception as e:
        print(f"Botステータス更新失敗: {e}")


async def presence_update_loop():
    await bot.wait_until_ready()
    while not bot.is_closed():
        await update_bot_presence()
        await asyncio.sleep(60)


# ========== VC ghost state 対策 ==========
def _get_bot_voice_channel(guild: discord.Guild):
    """Bot自身がDiscord上でVCに残って見える場合、そのチャンネルを返す。"""
    try:
        me = getattr(guild, "me", None)
        if me is None and getattr(bot, "user", None) is not None:
            me = guild.get_member(bot.user.id)
        voice_state = getattr(me, "voice", None)
        return getattr(voice_state, "channel", None)
    except Exception:
        return None


def _guild_has_bot_voice_state(guild: discord.Guild) -> bool:
    """discord.pyのVoiceClientまたはDiscord上のBot自身のvoice stateが残っているかを見る。"""
    try:
        vc = guild.voice_client
        if vc is not None:
            try:
                if vc.is_connected():
                    return True
            except Exception:
                pass
            if getattr(vc, "channel", None) is not None:
                return True
    except Exception:
        pass
    return _get_bot_voice_channel(guild) is not None


async def _request_leave_guild_voice(guild: discord.Guild, *, reason: str, force_disconnect: bool = False) -> bool:
    """VoiceClientが無いghost状態も含め、DiscordへVC退出要求を送る。"""
    guild_id = guild.id
    # 明示切断/自動退出は、この時点から新規読み上げ上はDISCONNECTEDとして扱う。
    confirmed_voice_disconnected_guilds.add(guild_id)
    _cancel_voice_reconnect_grace(guild_id)
    _cancel_episode_end(guild_id)
    voice_reconnect_episode.pop(guild_id, None)
    did_request = False
    vc = guild.voice_client

    if vc is not None:
        try:
            if vc.is_playing() or vc.is_paused():
                vc.stop()
        except Exception as e:
            print(f"VC退出前の再生停止に失敗: guild={guild_id} ({e})")

    # キューや再生中WAVは先に掃除する。生成中HTTP自体は止めず、完了後に破棄される。
    cleanup_guild_playback_state(guild_id)

    if vc is not None:
        try:
            connected = False
            try:
                connected = vc.is_connected()
            except Exception:
                connected = False

            if connected:
                await vc.disconnect(force=force_disconnect)
                did_request = True
            else:
                # VoiceClientはあるが接続判定が崩れている場合の保険。
                await vc.disconnect(force=True)
                did_request = True
        except Exception as e:
            print(f"VC退出要求に失敗: guild={guild_id} reason={reason} ({e})")

    if not did_request:
        # guild.voice_client が無いのに guild.me.voice だけ残るghost state向け。
        channel = _get_bot_voice_channel(guild)
        if channel is not None:
            try:
                await guild.change_voice_state(channel=None)
                did_request = True
                print(f"VC ghost state 退出要求: guild={guild_id} channel={getattr(channel, 'name', channel)} reason={reason}")
            except Exception as e:
                print(f"VC ghost state 退出要求に失敗: guild={guild_id} reason={reason} ({e})")

    return did_request


async def cleanup_startup_ghost_voice_states():
    """起動直後に、Bot自身だけがVCへ残って見えるghost stateを掃除する。"""
    global startup_voice_cleanup_done
    if startup_voice_cleanup_done:
        return
    startup_voice_cleanup_done = True

    for guild in list(getattr(bot, "guilds", [])):
        if guild.id in in_voice:
            continue
        if not _guild_has_bot_voice_state(guild):
            continue
        print(f"起動時VC残留状態を検出しました。退出を試みます: guild={guild.id}")
        try:
            await _request_leave_guild_voice(guild, reason="startup_ghost_cleanup", force_disconnect=True)
        except Exception as e:
            print(f"起動時VC残留状態の掃除に失敗: guild={guild.id} ({e})")


async def graceful_shutdown_voice_clients(reason: str = "shutdown"):
    """Bot終了時、接続中/残留中のVCへできるだけ退出要求を送る。"""
    global shutdown_voice_cleanup_started
    if shutdown_voice_cleanup_started:
        return
    shutdown_voice_cleanup_started = True

    guilds = list(getattr(bot, "guilds", []))
    targets = []
    for guild in guilds:
        if (
            guild.id in in_voice
            or guild.id in message_queue
            or guild.id in current_playing
            or guild.id in generating_messages
            or _guild_has_bot_voice_state(guild)
        ):
            targets.append(guild)

    if targets:
        print(f"終了時VCクリーンアップ開始: {len(targets)} guild(s) reason={reason}")

    for guild in targets:
        try:
            await _request_leave_guild_voice(guild, reason=reason, force_disconnect=False)
        except Exception as e:
            print(f"終了時VCクリーンアップ失敗: guild={guild.id} ({e})")

    cleanup_temp_files()
    if targets:
        # Discord側へvoice state更新が届く猶予。
        await asyncio.sleep(2)


# ========== イベント ==========
async def initialize_local_startup_once() -> bool:
    """Discordコマンド同期と独立して、ローカル初期化を一度だけ完了させる。"""
    global local_startup_initialized
    if local_startup_initialized:
        return True

    storage_ready = False
    try:
        initialize_sqlite_storage()
        storage_ready = bot_db_initialized
        if storage_ready:
            _seed_configured_auto_connect_memberships()
    except Exception as e:
        print(f"ローカル初期化中のbot.db処理に失敗: {e}")

    try:
        load_global_replacement_map()
    except Exception as e:
        print(f"ローカル初期化中のグローバル辞書読み込みに失敗: {e}")

    try:
        cleanup_json_auxiliary_files()
    except Exception as e:
        print(f"ローカル初期化中のJSON補助ファイル整理に失敗: {e}")

    try:
        cleanup_temp_files()
    except Exception as e:
        print(f"ローカル初期化中の一時音声ファイル整理に失敗: {e}")

    try:
        await validate_current_speaker_on_startup()
    except Exception as e:
        print(f"ローカル初期化中の話者確認に失敗: {e}")

    try:
        await cleanup_startup_ghost_voice_states()
    except Exception as e:
        print(f"ローカル初期化中のVC残留整理に失敗: {e}")

    if storage_ready:
        local_startup_initialized = True
        print("ローカル初期化完了。")
        return True

    print("ローカル初期化は未完了です。次回の on_ready で再試行します。")
    return False


@bot.event
async def on_ready():
    global command_tree_sync_succeeded, presence_task

    # Discord側のtree.sync失敗で、DB・辞書・一時ファイル・VC整理まで止めない。
    try:
        local_ready = await initialize_local_startup_once()
        if local_ready:
            # on_readyは初回だけでなく、新しいGateway READY後にも呼ばれる。
            # Discord側のGUILD_CREATE snapshotを現在の基準へ取り込み直すが、
            # この同期そのものでは自動接続を発火させない。
            _resync_auto_connect_memberships_from_ready_snapshot()
    except Exception as e:
        print(f"ローカル初期化に想定外エラー: {e}")

    # 再接続時も、Presence更新タスクが終了していれば安全に再起動する。
    if presence_task is None or presence_task.done():
        presence_task = asyncio.create_task(presence_update_loop())
    try:
        await update_bot_presence(force=True)
    except Exception as e:
        print(f"Botステータス更新に失敗: {e}")

    if not command_tree_sync_succeeded:
        try:
            synced = await bot.tree.sync()
            synced_count = len(synced)
            command_tree_sync_succeeded = True
            print(f"Discordコマンド同期完了: {synced_count}件")
        except Exception as e:
            print(f"Discordコマンド同期失敗: {e} / 次回の on_ready で再試行します。")

    print(
        "Bot is ready! "
        f"local_initialized={local_startup_initialized} "
        f"command_sync={command_tree_sync_succeeded}"
    )


def _get_current_bot_voice_channel(guild: discord.Guild):
    vc = getattr(guild, "voice_client", None)
    channel = getattr(vc, "channel", None) if vc is not None else None
    return channel or _get_bot_voice_channel(guild)


def _human_count(channel) -> int:
    return sum(1 for member in getattr(channel, "members", []) if not getattr(member, "bot", False))


def _human_member_ids(channel) -> set[int]:
    result = set()
    for member in getattr(channel, "members", []) or []:
        if getattr(member, "bot", False):
            continue
        member_id = getattr(member, "id", None)
        if member_id is not None:
            result.add(int(member_id))
    return result


def _human_voice_key(guild_id, channel_id):
    if guild_id is None or channel_id is None:
        return None
    return int(guild_id), int(channel_id)


def _seed_auto_connect_membership(guild: discord.Guild, channel, *, clear_guild: bool = True):
    """固定VCの現在人数を、自動接続の遷移追跡へ同期する。接続自体は行わない。"""
    guild_id = getattr(guild, "id", None)
    channel_id = getattr(channel, "id", None)
    key = _human_voice_key(guild_id, channel_id)
    if key is None:
        return
    if clear_guild:
        for existing_key in list(auto_connect_human_members):
            if existing_key[0] == int(guild_id) and existing_key != key:
                auto_connect_human_members.pop(existing_key, None)
    auto_connect_human_members[key] = _human_member_ids(channel)


def _seed_configured_auto_connect_memberships():
    """起動時に固定VCの在室者を基準化する。起動時自動接続は行わない。"""
    for guild in list(getattr(bot, "guilds", []) or []):
        settings = get_guild_settings(guild.id)
        channel_id = settings.get("auto_connect_channel_id")
        if channel_id is None:
            continue
        try:
            channel = guild.get_channel(int(channel_id))
        except Exception:
            channel = None
        if channel is not None:
            _seed_auto_connect_membership(guild, channel)


def _resync_auto_connect_memberships_from_ready_snapshot():
    """新しいREADY/GUILD_CREATE snapshotを0→1判定の基準へ同期する。接続は行わない。"""
    global auto_connect_membership_epoch
    auto_connect_membership_epoch += 1

    # 旧Gatewayセッション由来の未処理eventを新snapshotへ適用してはいけない。
    # task自体は強制cancelせず世代不一致で自然終了させ、新しいeventは新taskへ渡す。
    pending_human_voice_events.clear()
    human_voice_event_tasks.clear()
    auto_connect_human_members.clear()
    _seed_configured_auto_connect_memberships()
    return auto_connect_membership_epoch


async def _drain_human_voice_events(guild_id: int, epoch: int):
    """discord.pyの可変membersキャッシュではなく、同一Gateway世代のイベント順で0→1を確定する。"""
    current_task = asyncio.current_task()
    try:
        # 同一event-loop tickでdispatchされたvoice state更新をまとめる。
        await asyncio.sleep(0)
        if epoch != auto_connect_membership_epoch:
            return
        while True:
            if epoch != auto_connect_membership_epoch:
                return
            batch = pending_human_voice_events.get(guild_id)
            if not batch:
                return
            pending_human_voice_events[guild_id] = []
            if epoch != auto_connect_membership_epoch:
                return

            # 初回だけ、現在キャッシュ（batch適用後）からbatchを逆再生して
            # batch開始直前の在室集合を再構築する。
            channel_objects = {}
            involved_keys = set()
            for member, before_channel, after_channel in batch:
                for channel in (before_channel, after_channel):
                    if channel is None:
                        continue
                    key = _human_voice_key(guild_id, getattr(channel, "id", None))
                    if key is not None:
                        involved_keys.add(key)
                        channel_objects[key] = channel

            for key in involved_keys:
                if key in auto_connect_human_members:
                    continue
                members = _human_member_ids(channel_objects[key])
                for member, before_channel, after_channel in reversed(batch):
                    member_id = getattr(member, "id", None)
                    if member_id is None or getattr(member, "bot", False):
                        continue
                    before_key = _human_voice_key(guild_id, getattr(before_channel, "id", None) if before_channel is not None else None)
                    after_key = _human_voice_key(guild_id, getattr(after_channel, "id", None) if after_channel is not None else None)
                    if after_key == key and before_key != key:
                        members.discard(int(member_id))
                    if before_key == key and after_key != key:
                        members.add(int(member_id))
                auto_connect_human_members[key] = members

            triggers = []
            for member, before_channel, after_channel in batch:
                if getattr(member, "bot", False):
                    continue
                member_id = getattr(member, "id", None)
                if member_id is None:
                    continue
                member_id = int(member_id)
                before_key = _human_voice_key(guild_id, getattr(before_channel, "id", None) if before_channel is not None else None)
                after_key = _human_voice_key(guild_id, getattr(after_channel, "id", None) if after_channel is not None else None)
                if before_key == after_key:
                    continue

                if before_key is not None:
                    auto_connect_human_members.setdefault(before_key, set()).discard(member_id)

                if after_key is not None:
                    members = auto_connect_human_members.setdefault(after_key, set())
                    before_count = len(members)
                    members.add(member_id)
                    if before_count == 0 and len(members) == 1:
                        triggers.append((getattr(after_channel, "guild", None), after_channel, after_key))

            # 状態更新を全件完了してから接続I/Oを行う。
            for guild, channel, key in triggers:
                if epoch != auto_connect_membership_epoch:
                    return
                if guild is None or not auto_connect_human_members.get(key):
                    continue
                await _maybe_auto_connect_for_join(guild, channel, transition_confirmed=True)

            # 接続await中に追加イベントが来ていれば次のbatchを処理する。
            if not pending_human_voice_events.get(guild_id):
                return
    finally:
        if human_voice_event_tasks.get(guild_id) is current_task:
            human_voice_event_tasks.pop(guild_id, None)
        if not pending_human_voice_events.get(guild_id):
            pending_human_voice_events.pop(guild_id, None)


async def _handle_human_voice_transition(member, before_channel, after_channel):
    guild = getattr(member, "guild", None)
    if guild is None:
        channel = after_channel or before_channel
        guild = getattr(channel, "guild", None)
    if guild is None:
        return
    guild_id = int(guild.id)
    epoch = auto_connect_membership_epoch
    pending_human_voice_events.setdefault(guild_id, []).append((member, before_channel, after_channel))
    task = human_voice_event_tasks.get(guild_id)
    if task is None or task.done():
        task = asyncio.create_task(_drain_human_voice_events(guild_id, epoch), name=f"voice-events-{guild_id}")
        human_voice_event_tasks[guild_id] = task
    if task is not asyncio.current_task():
        await asyncio.shield(task)


def _bot_can_use_voice_channel(guild: discord.Guild, channel) -> bool:
    try:
        me = getattr(guild, "me", None)
        if me is None and getattr(bot, "user", None) is not None:
            me = guild.get_member(bot.user.id)
        if me is None:
            return False
        perms = channel.permissions_for(me)
        return bool(
            getattr(perms, "view_channel", False)
            and getattr(perms, "connect", False)
            and getattr(perms, "speak", False)
        )
    except Exception:
        return False


async def _connect_guild_to_voice_channel(guild: discord.Guild, channel, *, source: str) -> tuple[str, object | None]:
    """VC接続をguild単位で直列化する。move_toは絶対に行わない。"""
    guild_id = guild.id
    async with _get_voice_connection_lock(guild_id):
        state = _sync_in_voice_cache(guild)
        current_channel = _get_current_bot_voice_channel(guild)
        if state == VOICE_STATE_CONNECTED:
            if current_channel is not None and getattr(current_channel, "id", None) == getattr(channel, "id", None):
                return "already_target", getattr(guild, "voice_client", None) or in_voice.get(guild_id)
            return "already_other", getattr(guild, "voice_client", None) or in_voice.get(guild_id)
        if state == VOICE_STATE_RECONNECTING:
            return "reconnecting", getattr(guild, "voice_client", None) or in_voice.get(guild_id)

        # 新しい接続要求を開始する時点で、直前の実切断確定を解除する。
        # 再接続の猶予が残っていても、新しい接続の途中で確定掃除が走らないよう取り消す。
        _cancel_voice_reconnect_grace(guild_id)
        _cancel_episode_end(guild_id)
        voice_reconnect_episode.pop(guild_id, None)
        confirmed_voice_disconnected_guilds.discard(guild_id)
        try:
            vc = await channel.connect()
        except Exception as e:
            confirmed_voice_disconnected_guilds.add(guild_id)
            print(f"VC接続エラー: guild={guild_id} source={source} ({e})")
            return "failed", None

        # connect()完了直後の実状態をもう一度評価する。
        if vc is not None:
            in_voice[guild_id] = vc
        state = _sync_in_voice_cache(guild)
        if state == VOICE_STATE_CONNECTED:
            await update_bot_presence()
            return "connected", vc
        if state == VOICE_STATE_RECONNECTING:
            await update_bot_presence()
            return "reconnecting", vc

        confirmed_voice_disconnected_guilds.add(guild_id)
        in_voice.pop(guild_id, None)
        await update_bot_presence()
        return "failed", vc


async def _maybe_auto_connect_for_join(guild: discord.Guild, channel, *, transition_confirmed: bool = False):
    """固定VCが人間0→1になった時だけ自動接続する。"""
    settings = get_guild_settings(guild.id)
    if not settings.get("auto_connect_enabled"):
        return
    fixed_id = settings.get("auto_connect_channel_id")
    if fixed_id is None or int(fixed_id) != getattr(channel, "id", None):
        return
    if transition_confirmed:
        key = _human_voice_key(guild.id, getattr(channel, "id", None))
        if key is None or not auto_connect_human_members.get(key):
            return
    elif _human_count(channel) != 1:
        return
    if get_guild_voice_connection_state(guild) != VOICE_STATE_DISCONNECTED:
        return
    if not _bot_can_use_voice_channel(guild, channel):
        print(f"自動接続スキップ: Bot権限不足 guild={guild.id} channel={getattr(channel, 'id', None)}")
        return

    # 入室直後の競合を避けるため少し待つ。待っている間に状況が変わっていないか、待ったあとの現在の状態で取り直して確認する。
    # ・READY/GUILD_CREATEの再同期(世代の更新)が入ったら、その同期は接続しない決まりなので、この自動接続も取りやめる。
    # ・待つ間に人が出た、設定が変わった、固定VCが変わった、/connect等で接続状態が変わったときも、接続しない。
    settle_epoch = auto_connect_membership_epoch
    await asyncio.sleep(AUTO_CONNECT_SETTLE_SECONDS)
    if settle_epoch != auto_connect_membership_epoch:
        return
    if shutdown_voice_cleanup_started or bot.is_closed():
        return  # 終了処理と重なったときは、終了処理のあとに入らない
    live_channel = guild.get_channel(getattr(channel, "id", None))
    live_settings = get_guild_settings(guild.id)
    live_fixed_id = live_settings.get("auto_connect_channel_id")
    if (
        live_channel is None
        or not live_settings.get("auto_connect_enabled")
        or live_fixed_id is None
        or int(live_fixed_id) != live_channel.id
        or _human_count(live_channel) < 1
        or get_guild_voice_connection_state(guild) != VOICE_STATE_DISCONNECTED
    ):
        return
    channel = live_channel

    result, _ = await _connect_guild_to_voice_channel(guild, channel, source="auto_join")
    if result == "connected":
        print(f"[INFO] 自動接続: guild={guild.id} channel={getattr(channel, 'id', None)}")


@bot.event
async def on_guild_available(guild):
    # Discord側の障害でGuildが一時的に使えなくなり、新しいREADYなしで復帰した場合、on_readyは呼ばれない。
    # 復帰後のキャッシュで在室記録を作り直す。この同期そのものでは自動接続しない。ローカル初期化の前は何もしない。
    # 効果の範囲: 障害中に「入った」人が記録に無い状態は解消する。障害中に「退出した」人は、discord.py が復帰時に
    # 古いVoice状態を消さない（追加・更新だけを行う）ため、キャッシュに残り、記録にも残る場合がある（この修正では解消しない）。
    try:
        if local_startup_initialized:
            _resync_auto_connect_memberships_from_ready_snapshot()
    except Exception as e:
        print(f"Guild復帰後の自動接続在室記録の再同期に失敗: {e}")


@bot.event
async def on_message(message):
    if message.author.bot:
        return
    if message.guild is None:
        return

    guild_id = message.guild.id
    settings = get_guild_settings(guild_id)
    read_channel_id = settings.get("allowed_channel")
    if read_channel_id is None or message.channel.id != int(read_channel_id):
        return

    voice_state = _sync_in_voice_cache(message.guild)
    if voice_state == VOICE_STATE_DISCONNECTED:
        cleanup_guild_playback_state(guild_id)
        await update_bot_presence()
        return
    # RECONNECTING中も投稿はキューへ保持し、consumer側で既存VoiceClientの復旧を待つ。

    # ===== 添付ファイル解析 =====
    image_count = 0
    video_count = 0
    audio_count = 0
    file_type_counts = {}

    if message.attachments:
        for att in message.attachments:
            fname = att.filename.lower()

            if fname.endswith((".png", ".jpg", ".jpeg", ".gif", ".webp")):
                image_count += 1
            elif fname.endswith((".mp4", ".mov", ".avi", ".wmv", ".webm", ".mkv")):
                video_count += 1
            elif fname.endswith((".wav", ".mp3", ".ogg", ".m4a", ".flac")):
                audio_count += 1
            else:
                kind = classify_attachment_file(att.filename)
                file_type_counts[kind] = file_type_counts.get(kind, 0) + 1

    # ===== 本文のサニタイズ =====
    sanitized_message = await sanitize_message_content(message)

    # ===== 添付ファイルをまとめて表現 =====
    attach_parts = []

    if image_count > 0:
        attach_parts.append(f"画像が{image_count}件送信されました。")

    if video_count > 0:
        attach_parts.append(f"動画が{video_count}件送信されました。")

    if audio_count > 0:
        attach_parts.append(f"音声ファイルが{audio_count}件送信されました。")

    for kind, count in file_type_counts.items():
        attach_parts.append(f"{kind}が{count}件送信されました。")

    # ===== 本文の truncate はここでだけ行う =====
    if sanitized_message:
        truncated_text = truncate_message(sanitized_message, settings.get("message_limit", DEFAULT_MESSAGE_LIMIT))
    else:
        truncated_text = ""

    # ===== 本文と添付説明を分けてキューへ保存 =====
    # 本文は再生直前の辞書置換後にも message_limit を適用する。
    # 添付説明は辞書置換の対象外とし、本文制限後に追加する。
    attachment_summary = " ".join(attach_parts)

    # ===== キューに追加 =====
    if guild_id not in message_queue:
        message_queue[guild_id] = []

    queue_item = (message.id, truncated_text, attachment_summary)
    if not message_queue[guild_id]:
        message_queue[guild_id].append(queue_item)
        if not _is_guild_playback_busy(guild_id):
            await play_next_in_queue(guild_id)
    else:
        message_queue[guild_id].append(queue_item)


def _voice_reconnect_within_total_limit(guild_id) -> bool:
    """channel=None を猶予で扱ってよいか。最初のchannel=Noneからの通算が上限を超えたらFalse(従来どおり確定掃除)。"""
    now = time.monotonic()
    start, last = voice_reconnect_episode.get(guild_id, (now, now))
    if now - last > VOICE_RECONNECT_EPISODE_GAP_SECONDS:
        start = now  # 前回から十分空いた。別の出来事として数え直す。
    if now - start > VOICE_RECONNECT_TOTAL_LIMIT_SECONDS:
        return False
    voice_reconnect_episode[guild_id] = (start, now)
    return True


def _cancel_episode_end(guild_id) -> None:
    task = voice_episode_end_tasks.pop(guild_id, None)
    if task is not None and not task.done():
        task.cancel()


async def _end_episode_when_connected(guild_id) -> None:
    """入り直しの通知の後、VoiceClientが実際に接続済みになったら、再接続の通算を終える(最大 VOICE_EPISODE_WAIT_SECONDS 待つ)。"""
    try:
        waited = 0.0
        while waited < VOICE_EPISODE_WAIT_SECONDS:
            await asyncio.sleep(VOICE_EPISODE_POLL_SECONDS)
            waited += VOICE_EPISODE_POLL_SECONDS
            guild = _get_guild_object(guild_id)
            vc = getattr(guild, "voice_client", None) if guild is not None else None
            try:
                connected = bool(vc is not None and vc.is_connected())
            except Exception:
                connected = False
            if connected:
                voice_reconnect_episode.pop(guild_id, None)  # 安定して戻った。次の切断は、新しい出来事として、猶予から数える。
                return
    except asyncio.CancelledError:
        return
    finally:
        if voice_episode_end_tasks.get(guild_id) is asyncio.current_task():
            voice_episode_end_tasks.pop(guild_id, None)


def _schedule_episode_end(guild_id) -> None:
    _cancel_episode_end(guild_id)
    voice_episode_end_tasks[guild_id] = asyncio.get_running_loop().create_task(_end_episode_when_connected(guild_id))


def _cancel_voice_reconnect_grace(guild_id) -> None:
    task = voice_reconnect_grace_tasks.pop(guild_id, None)
    if task is not None and not task.done():
        task.cancel()


async def _voice_reconnect_grace_worker(guild_id) -> None:
    """猶予の間にBot自身がVCへ戻らなければ、従来どおり実切断として確定掃除する。"""
    try:
        await asyncio.sleep(VOICE_RECONNECT_GRACE_SECONDS)
    except asyncio.CancelledError:
        return  # VCへ戻った(または明示切断された)。掃除しない。
    if voice_reconnect_grace_tasks.get(guild_id) is asyncio.current_task():
        voice_reconnect_grace_tasks.pop(guild_id, None)
    guild = _get_guild_object(guild_id)
    if guild is not None and _get_bot_voice_channel(guild) is not None:
        return  # 戻っている。
    if guild_id in confirmed_voice_disconnected_guilds:
        return  # 明示切断の経路が既に確定掃除済み。
    voice_reconnect_episode.pop(guild_id, None)
    confirmed_voice_disconnected_guilds.add(guild_id)
    if guild_id not in disconnecting_guilds:
        cleanup_guild_playback_state(guild_id)
    await update_bot_presence()


def _start_voice_reconnect_grace(guild_id) -> None:
    _cancel_episode_end(guild_id)  # まだ戻りきらないうちの再度の切断: 通算は続く
    existing = voice_reconnect_grace_tasks.get(guild_id)
    if existing is not None and not existing.done():
        return  # 猶予は延長しない(再接続が戻らない場合に掃除が遅れ続けないため)。
    voice_reconnect_grace_tasks[guild_id] = asyncio.get_running_loop().create_task(_voice_reconnect_grace_worker(guild_id))


@bot.event
async def on_voice_state_update(member, before, after):
    # Bot自身のvoice stateは実切断確定/再接続完了のauthorityとして扱う。
    if getattr(member, "bot", False):
        bot_user = getattr(bot, "user", None)
        if bot_user is None or getattr(member, "id", None) != getattr(bot_user, "id", None):
            return

        guild = getattr(member, "guild", None)
        if guild is None:
            channel = getattr(after, "channel", None) or getattr(before, "channel", None)
            guild = getattr(channel, "guild", None)
        if guild is None:
            return

        guild_id = guild.id
        if getattr(after, "channel", None) is None:
            if (
                guild_id not in disconnecting_guilds
                and guild_id not in confirmed_voice_disconnected_guilds
                and getattr(guild, "voice_client", None) is not None
                and _voice_reconnect_within_total_limit(guild_id)
            ):
                # VoiceClientが残っている間のchannel=Noneは、discord.py自身の再接続(1006等)である可能性が高い。
                # 即座に掃除せず、猶予内にVCへ戻らなかった場合だけ実切断として確定する。
                # この間の投稿は get_guild_voice_connection_state が RECONNECTING と判定してキューへ保持する。
                _start_voice_reconnect_grace(guild_id)
            else:
                # Bot自身のvoice stateが消えたイベントを実切断のauthorityとする。
                _cancel_voice_reconnect_grace(guild_id)
                _cancel_episode_end(guild_id)
                voice_reconnect_episode.pop(guild_id, None)
                confirmed_voice_disconnected_guilds.add(guild_id)
                # 明示disconnect中は既に共通経路が掃除済み。外部実切断時だけここで確定掃除する。
                if guild_id not in disconnecting_guilds:
                    cleanup_guild_playback_state(guild_id)
        else:
            _cancel_voice_reconnect_grace(guild_id)
            vc_now = getattr(guild, "voice_client", None)
            try:
                if vc_now is not None and vc_now.is_connected():
                    _cancel_episode_end(guild_id)
                    voice_reconnect_episode.pop(guild_id, None)  # 既に接続済み。通算を終える。
                elif vc_now is not None:
                    _schedule_episode_end(guild_id)  # 通常はこちら: 接続済みになるのを待ってから通算を終える
            except Exception:
                pass
            confirmed_voice_disconnected_guilds.discard(guild_id)
            _sync_in_voice_cache(guild)
            # 再接続完了で待機キューがある場合はconsumerを再起動してよい。
            if message_queue.get(guild_id) and not _is_guild_playback_busy(guild_id):
                request_queue_consumer(guild_id)
        await update_bot_presence()
        return

    # 人間イベントは受信したGateway世代を固定する。
    # transition処理のawait中に新しいREADY/GUILD_CREATEへ切り替わった場合、
    # このcallbackが保持しているbefore/afterは旧世代のsnapshotなので、
    # 新世代のVCへ自動退出を適用してはいけない。
    event_epoch = auto_connect_membership_epoch

    # 人間が固定VCへ新しく入った場合、0→1だけを自動接続トリガーにする。
    after_channel = getattr(after, "channel", None)
    before_channel = getattr(before, "channel", None)
    if before_channel is not after_channel or (
        before_channel is not None
        and after_channel is not None
        and getattr(before_channel, "id", None) != getattr(after_channel, "id", None)
    ):
        await _handle_human_voice_transition(member, before_channel, after_channel)
        if event_epoch != auto_connect_membership_epoch:
            return

    # 自動退出: in_voiceではなく、Bot自身が実際にいるVCを基準にする。
    if before_channel is None:
        return

    stale_guild = getattr(before_channel, "guild", None)
    guild_id = getattr(stale_guild, "id", None)
    if guild_id is None or guild_id in disconnecting_guilds:
        return

    # await後は古いGuild/VoiceChannelオブジェクトをそのまま使わず、
    # 現在のDiscordキャッシュから同じguild/channelを取り直す。
    guild = bot.get_guild(int(guild_id)) or stale_guild
    channel_id = getattr(before_channel, "id", None)
    current_channel = guild.get_channel(int(channel_id)) if channel_id is not None else None
    if current_channel is None:
        return

    bot_channel = _get_current_bot_voice_channel(guild)
    if bot_channel is None or getattr(bot_channel, "id", None) != getattr(current_channel, "id", None):
        return

    if _human_count(current_channel) > 0:
        return

    await disconnect_voice(guild, "auto")


async def disconnect_voice(guild: discord.Guild, reason: str, interaction: discord.Interaction | None = None):
    """切断処理を一箇所にまとめ、通常VC/ghost stateの両方を扱う。"""
    guild_id = guild.id

    if guild_id in disconnecting_guilds:
        return

    disconnecting_guilds.add(guild_id)
    try:
        did_request = await _request_leave_guild_voice(guild, reason=reason, force_disconnect=False)

        # 残骸掃除の保険。再生中ファイルはschedule側で処理される。
        cleanup_temp_files()
        await update_bot_presence()

        if reason == "auto":
            print(f"[INFO] 自動切断: ギルド {guild_id}")
        else:
            print(f"[INFO] 切断: ギルド {guild_id}")
            if interaction is not None:
                if did_request:
                    await _send(interaction, "ボイスチャンネルから退出しました。", ephemeral=False)
                else:
                    await _send(interaction, "Botはボイスチャンネルにいません。", ephemeral=False)
    finally:
        disconnecting_guilds.discard(guild_id)


# ========== Interaction 応答ユーティリティ ==========
DISCORD_MESSAGE_LIMIT = 2000
DISCORD_SAFE_CHUNK = 1900  # 余裕を持たせる

async def _defer_once(interaction: discord.Interaction, ephemeral: bool = False):
    """Discordの『応答がありません』を避けるため、未応答ならdeferする。"""
    try:
        if not interaction.response.is_done():
            await interaction.response.defer(ephemeral=ephemeral)
    except Exception:
        # すでに応答済み / 状態によって例外になることがあるため握りつぶす
        pass

async def _send(interaction: discord.Interaction, content: str, *, ephemeral: bool = False):
    """response済みかどうかで response / followup を切り替える。"""
    if interaction.response.is_done():
        await interaction.followup.send(content, ephemeral=ephemeral)
    else:
        await interaction.response.send_message(content, ephemeral=ephemeral)

async def _require_guild_context(interaction: discord.Interaction) -> bool:
    """スラッシュコマンドをサーバー内実行に限定するための関数内ガード。"""
    if interaction.guild is not None:
        return True
    await _send(interaction, "このコマンドはサーバーの中でお使いください。", ephemeral=True)
    return False


async def _send_long(interaction: discord.Interaction, content: str, *, ephemeral: bool = False):
    """2000文字上限を超える場合は分割して送る。"""
    if len(content) <= DISCORD_MESSAGE_LIMIT:
        await _send(interaction, content, ephemeral=ephemeral)
        return

    # まずACK
    await _defer_once(interaction, ephemeral=ephemeral)

    # 分割送信
    for i in range(0, len(content), DISCORD_SAFE_CHUNK):
        await interaction.followup.send(content[i:i+DISCORD_SAFE_CHUNK], ephemeral=ephemeral)


async def _defer_component_once(interaction: discord.Interaction) -> bool:
    """ボタン/セレクト操作の「インタラクションに失敗しました」抑制用ACK。"""
    try:
        if not interaction.response.is_done():
            await interaction.response.defer()
        return True
    except Exception as e:
        # まれにDiscord側でInteractionが先に失効することがある。
        # ここで落とすと設定処理まで止まるため、ログだけ出して続行する。
        print(f"Interaction defer失敗: {e}")
        return False


async def _edit_component_message(
    interaction: discord.Interaction,
    *,
    content: str | None = None,
    view: discord.ui.View | None = None,
):
    """defer後に、コンポーネントが付いたBotメッセージを安全に編集する。"""
    try:
        if interaction.message is not None:
            return await interaction.message.edit(content=content, view=view)
        return await interaction.edit_original_response(content=content, view=view)
    except Exception as e:
        print(f"Interactionメッセージ編集失敗: {e}")
        return None



# ========== 読み上げ辞書 上書き確認UI ==========
def _shorten_dict_display(value: str, max_len: int = 80) -> str:
    """辞書の登録内容そのものは切らず、Discord上の表示だけ短縮する。"""
    value = str(value)
    if len(value) <= max_len:
        return value
    return value[:max_len] + "..."


def _validate_dictionary_entry_lengths(original: str, replacement: str) -> str | None:
    """ユーザー辞書の登録語・読み替えが安全上限内か確認する。"""
    if len(original) > DICT_ORIGINAL_MAX_LENGTH:
        return f"登録する言葉は{DICT_ORIGINAL_MAX_LENGTH}文字以内にしてください。"
    if len(replacement) > DICT_REPLACEMENT_MAX_LENGTH:
        return f"読み方は{DICT_REPLACEMENT_MAX_LENGTH}文字以内にしてください。"
    return None


def _settings_save_failure_message(subject: str) -> str:
    return (
        f"{subject}を保存できなかったため、変更していません。"
        "もう一度お試しください。繰り返す場合は、Botの管理者にご連絡ください。"
    )


def _dictionary_save_failure_message() -> str:
    return _settings_save_failure_message("読み方の登録")


def _build_overwrite_confirm_message(original: str, existing: str, replacement: str) -> str:
    return (
        f"『{_shorten_dict_display(original)}』はすでに『{_shorten_dict_display(existing)}』で登録されています。\n"
        f"『{_shorten_dict_display(replacement)}』に変更しますか？"
    )


class DictOverwriteConfirmView(discord.ui.View):
    """読み上げ辞書の上書きをボタンで確認する。"""

    def __init__(self, author_id: int, original: str, existing: str, replacement: str, timeout: float = 60):
        super().__init__(timeout=timeout)
        self.author_id = author_id
        self.original = original
        self.existing = existing
        self.replacement = replacement
        self.message = None
        self.finished = False

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.author_id:
            await interaction.response.send_message("この操作は、コマンドを使った方だけが行えます。", ephemeral=True)
            return False
        return True

    def _disable_all_buttons(self):
        for child in self.children:
            child.disabled = True

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        self._disable_all_buttons()
        if self.message is not None:
            try:
                await self.message.edit(content="操作がなかったため、変更をやめました。", view=None)
            except Exception as e:
                print(f"辞書上書き確認タイムアウト後の表示更新失敗: {e}")

    @discord.ui.button(label="はい", style=discord.ButtonStyle.success)
    async def confirm_overwrite(self, interaction: discord.Interaction, button: discord.ui.Button):
        self.finished = True
        current = replacement_map.get(self.original)

        if current == self.replacement:
            self._disable_all_buttons()
            await interaction.response.edit_message(
                content=f"すでに同じ内容で登録されています：『{_shorten_dict_display(self.original)}』→『{_shorten_dict_display(self.replacement)}』",
                view=None,
            )
            self.stop()
            return

        if current != self.existing:
            self._disable_all_buttons()
            if current is None:
                msg = "確認している間に登録が削除されていたため、変更を中止しました。"
            else:
                msg = (
                    "確認している間に別の内容へ変わっていたため、変更を中止しました。\n"
                    f"いまの登録：『{_shorten_dict_display(self.original)}』→『{_shorten_dict_display(current)}』"
                )
            await interaction.response.edit_message(content=msg, view=None)
            self.stop()
            return

        replacement_map[self.original] = self.replacement
        if not save_replacement_map():
            replacement_map[self.original] = self.existing
            self._disable_all_buttons()
            await interaction.response.edit_message(
                content=_dictionary_save_failure_message(),
                view=None,
            )
            self.stop()
            return

        self._disable_all_buttons()
        await interaction.response.edit_message(
            content=f"読み方を変更しました：『{_shorten_dict_display(self.original)}』→『{_shorten_dict_display(self.replacement)}』",
            view=None,
        )
        self.stop()

    @discord.ui.button(label="いいえ", style=discord.ButtonStyle.secondary)
    async def cancel_overwrite(self, interaction: discord.Interaction, button: discord.ui.Button):
        self.finished = True
        self._disable_all_buttons()
        await interaction.response.edit_message(content="変更をやめました。", view=None)
        self.stop()


# ========== グローバル辞書 表示UI ==========
GLOBAL_DICT_PREVIEW_MAX_ENTRIES = 50
GLOBAL_DICT_SEARCH_MAX_RESULTS = 30


def _format_dict_entry(original: str, replacement: str) -> str:
    return f"『{_shorten_dict_display(original)}』 → 『{_shorten_dict_display(replacement)}』"


def _build_global_dict_full_text() -> str:
    entries = [_format_dict_entry(k, v) for k, v in global_replacement_map.items()]
    version = global_replacement_meta.get("version") or global_replacement_meta.get("generated_at") or "unknown"
    header = f"グローバル辞書のすべて（{len(global_replacement_map)}件 / 版 {version}）："
    return header + "\n" + "\n".join(entries)


def _build_global_dict_preview_text(max_entries: int = GLOBAL_DICT_PREVIEW_MAX_ENTRIES) -> str:
    version = global_replacement_meta.get("version") or global_replacement_meta.get("generated_at") or "unknown"
    entries = list(global_replacement_map.items())
    lines = [
        f"グローバル辞書: 読み込み済み（{len(entries)}件 / 版 {version}）",
        "先頭の内容を表示します。すべて見る場合は下のボタンを押してください。",
        "",
    ]

    shown = 0
    # 通常のメッセージ送信で2000文字制限に触れないよう、件数と文字数の両方で抑える。
    for k, v in entries[:max_entries]:
        line = _format_dict_entry(k, v)
        candidate = "\n".join(lines + [line])
        if len(candidate) > DISCORD_SAFE_CHUNK:
            break
        lines.append(line)
        shown += 1

    if len(entries) > shown:
        omitted_line = f"...ほか {len(entries) - shown} 件"
        if len("\n".join(lines + [omitted_line])) <= DISCORD_MESSAGE_LIMIT:
            lines.append(omitted_line)
    lines[1] = f"先頭 {shown} 件を表示しています。すべて見る場合は下のボタンを押してください。"
    return "\n".join(lines)


class GlobalDictFullListView(discord.ui.View):
    """グローバル辞書の全文表示をボタンで確認する。"""

    def __init__(self, author_id: int, timeout: float = 60):
        super().__init__(timeout=timeout)
        self.author_id = author_id
        self.message = None
        self.finished = False

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.author_id:
            await interaction.response.send_message("この操作は、コマンドを使った方だけが行えます。", ephemeral=True)
            return False
        return True

    def _disable_all_buttons(self):
        for child in self.children:
            child.disabled = True

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        self._disable_all_buttons()
        if self.message is not None:
            try:
                await self.message.edit(content="操作がなかったため、表示をやめました。", view=None)
            except Exception as e:
                print(f"グローバル辞書全文表示タイムアウト後の表示更新失敗: {e}")

    @discord.ui.button(label="全文表示", style=discord.ButtonStyle.primary)
    async def show_full(self, interaction: discord.Interaction, button: discord.ui.Button):
        self.finished = True
        self._disable_all_buttons()
        await _defer_component_once(interaction)
        await _edit_component_message(
            interaction,
            content=f"グローバル辞書のすべてを送信します（{len(global_replacement_map)}件）。",
            view=None,
        )
        if not global_replacement_map:
            await interaction.followup.send("グローバル辞書が読み込めていないか、中身が空です。", ephemeral=False)
            self.stop()
            return
        await _send_long(interaction, _build_global_dict_full_text(), ephemeral=False)
        self.stop()

    @discord.ui.button(label="キャンセル", style=discord.ButtonStyle.secondary)
    async def cancel(self, interaction: discord.Interaction, button: discord.ui.Button):
        self.finished = True
        self._disable_all_buttons()
        await _defer_component_once(interaction)
        await _edit_component_message(interaction, content="表示をやめました。", view=None)
        self.stop()


# ========== 話者/スタイル設定UI ==========
def _shorten_select_text(value: str, max_len: int = 100) -> str:
    value = str(value)
    if len(value) <= max_len:
        return value
    return value[:max_len - 3] + "..."


def _get_display_name(user) -> str:
    return getattr(user, "display_name", None) or getattr(user, "name", None) or str(getattr(user, "id", "unknown"))


def _set_voice_config_session(user) -> bool:
    """話者設定UIの同時操作を防ぐ。Trueなら取得成功。"""
    global voice_config_user_id, voice_config_user_name
    if voice_config_user_id is not None:
        return False
    voice_config_user_id = int(user.id)
    voice_config_user_name = _get_display_name(user)
    return True


def _clear_voice_config_session(author_id: int | None = None):
    global voice_config_user_id, voice_config_user_name
    if author_id is None or voice_config_user_id == author_id:
        voice_config_user_id = None
        voice_config_user_name = None


def _sanitize_style_records(styles) -> tuple[list[dict], int]:
    """Aivis /speakers内のstyleをUIへ渡せる形式だけに絞る。"""
    if not isinstance(styles, list):
        return [], 1

    valid = []
    rejected = 0
    for style in styles:
        if not isinstance(style, dict):
            rejected += 1
            continue
        name = style.get("name")
        style_id = style.get("id")
        if not isinstance(name, str) or not name.strip():
            rejected += 1
            continue
        if isinstance(style_id, bool) or not isinstance(style_id, int):
            rejected += 1
            continue
        normalized = dict(style)
        normalized["name"] = name.strip()
        normalized["id"] = style_id
        valid.append(normalized)
    return valid, rejected


def _sanitize_speaker_records(speakers) -> tuple[list[dict], int]:
    """話者とstyleを型検証し、有効styleを1件以上持つ話者だけ返す。"""
    if not isinstance(speakers, list):
        return [], 1

    valid = []
    rejected = 0
    for speaker in speakers:
        if not isinstance(speaker, dict):
            rejected += 1
            continue
        name = speaker.get("name")
        if not isinstance(name, str) or not name.strip():
            rejected += 1
            continue
        styles, style_rejected = _sanitize_style_records(speaker.get("styles"))
        rejected += style_rejected
        if not styles:
            rejected += 1
            continue
        normalized = dict(speaker)
        normalized["name"] = name.strip()
        normalized["styles"] = styles
        valid.append(normalized)
    return valid, rejected


def _extract_speaker_options(speakers: list[dict]) -> list[discord.SelectOption]:
    valid_speakers, _ = _sanitize_speaker_records(speakers)
    options = []
    for idx, speaker in enumerate(valid_speakers[:25]):
        name = speaker["name"]
        styles = speaker["styles"]
        desc = f"スタイル {len(styles)}件"
        options.append(discord.SelectOption(label=_shorten_select_text(name), value=str(idx), description=_shorten_select_text(desc)))
    return options


def _extract_style_options(styles: list[dict]) -> list[discord.SelectOption]:
    valid_styles, _ = _sanitize_style_records(styles)
    options = []
    for idx, style in enumerate(valid_styles[:25]):
        name = style["name"]
        style_id = style["id"]
        desc = f"ID: {style_id}"
        options.append(discord.SelectOption(label=_shorten_select_text(name), value=str(idx), description=_shorten_select_text(desc)))
    return options


class VoiceConfigBaseView(discord.ui.View):
    def __init__(self, author_id: int, timeout: float = 120):
        super().__init__(timeout=timeout)
        self.author_id = int(author_id)
        self.message = None
        self.finished = False

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.author_id:
            await interaction.response.send_message("この操作は、コマンドを使った方だけが行えます。", ephemeral=True)
            return False
        return True

    async def on_timeout(self):
        if self.finished:
            return
        self.finished = True
        _clear_voice_config_session(self.author_id)
        if self.message is not None:
            try:
                await self.message.edit(content="操作がなかったため、話者の設定をやめました。", view=None)
            except Exception as e:
                print(f"話者設定タイムアウト後の表示更新失敗: {e}")


class SpeakerSelect(discord.ui.Select):
    def __init__(self, speakers: list[dict]):
        super().__init__(placeholder="話者を選んでください", min_values=1, max_values=1, options=_extract_speaker_options(speakers), row=0)
        self.speakers = speakers

    async def callback(self, interaction: discord.Interaction):
        view: VoiceSpeakerSelectView = self.view
        idx = int(self.values[0])
        speaker = self.speakers[idx]
        raw_styles = speaker.get("styles")
        styles, rejected_styles = _sanitize_style_records(raw_styles)
        speaker_name = str(speaker.get("name") or f"話者 {idx + 1}")

        await _defer_component_once(interaction)

        if not styles:
            view.finished = True
            _clear_voice_config_session(view.author_id)
            detail = "情報を読み取れませんでした。" if rejected_styles else "使えるスタイルがありません。"
            await _edit_component_message(
                interaction,
                content=f"『{speaker_name}』の{detail}",
                view=None,
            )
            view.stop()
            return

        style_view = VoiceStyleSelectView(author_id=view.author_id, guild_id=view.guild_id, speaker=speaker, speaker_name=speaker_name, styles=styles)
        view.finished = True
        view.stop()
        edited_message = await _edit_component_message(
            interaction,
            content=f"話者：『{_shorten_dict_display(speaker_name)}』\n次にスタイルを選んでください。",
            view=style_view,
        )
        if edited_message is None:
            # スタイル選択のViewを表示できなかった場合も、timeoutのtaskは始まらない。sessionを解放する。
            style_view.finished = True
            style_view.stop()
            _clear_voice_config_session(view.author_id)
            return
        style_view.message = edited_message


class VoiceSpeakerSelectView(VoiceConfigBaseView):
    def __init__(self, author_id: int, guild_id: int, speakers: list[dict], timeout: float = 120):
        super().__init__(author_id=author_id, timeout=timeout)
        self.guild_id = int(guild_id)
        self.add_item(SpeakerSelect(speakers))

    @discord.ui.button(label="キャンセル", style=discord.ButtonStyle.secondary, row=1)
    async def cancel(self, interaction: discord.Interaction, button: discord.ui.Button):
        await _defer_component_once(interaction)
        self.finished = True
        _clear_voice_config_session(self.author_id)
        await _edit_component_message(interaction, content="話者の設定をやめました。", view=None)
        self.stop()


class StyleSelect(discord.ui.Select):
    def __init__(self, speaker: dict, speaker_name: str, styles: list[dict]):
        super().__init__(placeholder="スタイルを選択してください", min_values=1, max_values=1, options=_extract_style_options(styles), row=0)
        self.speaker = speaker
        self.speaker_name = speaker_name
        self.styles = styles

    async def callback(self, interaction: discord.Interaction):
        view: VoiceStyleSelectView = self.view
        idx = int(self.values[0])
        style = self.styles[idx]
        style_id = style.get("id")
        style_name = str(style.get("name") or f"スタイル {idx + 1}")

        await _defer_component_once(interaction)

        if style_id is None:
            view.finished = True
            _clear_voice_config_session(view.author_id)
            await _edit_component_message(interaction, content="選んだスタイルの情報を読み取れなかったため、設定を中止しました。", view=None)
            view.stop()
            return

        try:
            settings = update_guild_settings(
                view.guild_id,
                speaker=str(style_id),
                speaker_name=self.speaker_name,
                style_name=style_name,
            )
        except Exception as e:
            print(f"話者設定のDB保存に失敗: {e}")
            view.finished = True
            _clear_voice_config_session(view.author_id)
            await _edit_component_message(
                interaction,
                content=_settings_save_failure_message("話者の設定"),
                view=None,
            )
            view.stop()
            return

        adapter.speaker = str(settings["speaker"])

        view.finished = True
        _clear_voice_config_session(view.author_id)
        await _edit_component_message(
            interaction,
            content=(
                "話者を"
                f"『{_shorten_dict_display(settings["speaker_name"])} / {_shorten_dict_display(settings["style_name"])}』にしました。"
            ),
            view=None,
        )
        view.stop()


class VoiceStyleSelectView(VoiceConfigBaseView):
    def __init__(self, author_id: int, guild_id: int, speaker: dict, speaker_name: str, styles: list[dict], timeout: float = 120):
        super().__init__(author_id=author_id, timeout=timeout)
        self.guild_id = int(guild_id)
        self.add_item(StyleSelect(speaker, speaker_name, styles))

    @discord.ui.button(label="キャンセル", style=discord.ButtonStyle.secondary, row=1)
    async def cancel(self, interaction: discord.Interaction, button: discord.ui.Button):
        await _defer_component_once(interaction)
        self.finished = True
        _clear_voice_config_session(self.author_id)
        await _edit_component_message(interaction, content="話者の設定をやめました。", view=None)
        self.stop()


# ========== スラッシュコマンド ==========

@bot.tree.command(name="help", description="使えるコマンドの説明を表示します")
@discord.app_commands.guild_only()
async def slash_help(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    lines = [
        f"**{_get_bot_display_name(interaction)} ヘルプ**",
        "",
        "読み上げを始めるには、`/set_read_channel` と `/connect` の2つが必要です。",
        "",
        "**ボイスチャンネル**",
        "`/connect` - あなたがいるボイスチャンネルにBotを呼びます。",
        "`/disconnect` - Botをボイスチャンネルから退出させます。",
        "※ Botが別のボイスチャンネルにいるときは移動しません。",
        "　一度 `/disconnect` してから `/connect` してください。",
        "",
        "**読み上げを止める**",
        "`/skip` - いま読んでいる、または次に読む1件を飛ばします。",
        "`/skip_queue` - いま読んでいる分と、順番待ちをすべて飛ばします。",
        "",
        "**状態を確認する**",
        "`/status` - Botの状態を短く表示します。読み上げが止まったときの確認用です。",
        "`/status_detail` - 状態を詳しく表示します。原因を調べたいときに使います。",
        "",
        "**読み上げの設定**",
        "`/set_read_channel` - 読み上げるテキストチャンネルを決めます。この設定がないと読み上げません。",
        "`/show_read_channel` - 読み上げるチャンネルの設定を確認します。",
        "`/set_speaker` - AivisSpeechの話者とスタイルを選びます。",
        "`/set_limit` - 1回に読み上げる文字数の上限を決めます。50〜1000文字。初期値は200文字です。",
        "",
        "**自動で入る設定**",
        "`/auto_connect set` - 自動で入るボイスチャンネルを決めて、設定をオンにします。",
        "`/auto_connect enable` - 自動で入る設定をオンに戻します。",
        "`/auto_connect disable` - 自動で入る設定をオフにします。",
        "※ 設定したチャンネルに最初の1人が入ったときだけ、Botが自動で入ります。",
        "",
        "**読み方の登録**",
        "`/add_dict` - 言葉の読み方を登録します。例：「乙」を「おつかれ」と読ませる。",
        "`/remove_dict` - 登録した読み方を削除します。",
        "`/list_dict` - 登録した読み方を一覧で表示します。",
        "`/search_dict` - 登録した読み方を検索します。",
        "",
        "**はじめから入っている辞書**（グローバル辞書）",
        "`/list_global_dict` - はじめから入っている辞書を表示します。",
        "`/search_global_dict` - はじめから入っている辞書を検索します。",
        "",
        "**そのほか**",
        "`/help` - この説明を表示します。",
        "※ スタンプ（Sticker）は読み上げません。",
    ]
    await _send_long(interaction, "\n".join(lines), ephemeral=False)


@bot.tree.command(name="set_speaker", description="AivisSpeechの話者とスタイルを選びます")
@discord.app_commands.guild_only()
async def slash_set_speaker(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    if voice_config_user_id is not None:
        if voice_config_user_id == interaction.user.id:
            await _send(interaction, "すでにあなたが話者を設定中です。表示されている選択を終えるか、しばらくお待ちください。", ephemeral=False)
        else:
            await _send(interaction, f"いま {_shorten_dict_display(voice_config_user_name or '別の方')} さんが話者を設定中です。終わってからもう一度お試しください。", ephemeral=False)
        return

    if not _set_voice_config_session(interaction.user):
        await _send(interaction, "いまほかの方が話者を設定中です。終わってからもう一度お試しください。", ephemeral=False)
        return

    try:
        speakers = await asyncio.to_thread(adapter.get_speakers)
    except Exception as e:
        _clear_voice_config_session(interaction.user.id)
        print(f"Aivis話者一覧取得エラー: {e}")
        await _send(interaction, "AivisSpeechから話者の一覧を受け取れませんでした。AivisSpeechが起動しているか確認してください。", ephemeral=False)
        return

    speakers, rejected_speaker_items = _sanitize_speaker_records(speakers)
    if not speakers:
        _clear_voice_config_session(interaction.user.id)
        if rejected_speaker_items:
            message = "AivisSpeechから受け取った話者の一覧を読み取れなかったため、設定を始められませんでした。"
        else:
            message = "AivisSpeechに使える話者が見つかりませんでした。"
        await _send(interaction, message, ephemeral=False)
        return

    settings = get_guild_settings(interaction.guild.id)
    view = VoiceSpeakerSelectView(author_id=interaction.user.id, guild_id=interaction.guild.id, speakers=speakers, timeout=120)
    note = ""
    if len(speakers) > 25:
        note = "\n※ Discordの仕様で、先頭25件までしか表示できません。"

    try:
        msg = await interaction.followup.send(
            f"いまの話者：『{_shorten_dict_display(settings["speaker_name"])} / {_shorten_dict_display(settings["style_name"])}』\n話者を選んでください。{note}",
            view=view,
            ephemeral=False,
            wait=True,
        )
    except Exception as e:
        # Viewが付いたメッセージが送れなかった場合、timeoutのtaskは始まらない。sessionを残さない。
        view.finished = True
        view.stop()
        _clear_voice_config_session(interaction.user.id)
        print(f"話者選択メッセージの送信に失敗: {e}")
        return
    view.message = msg


@bot.tree.command(name="connect", description="あなたがいるボイスチャンネルにBotを呼びます")
@discord.app_commands.guild_only()
async def slash_connect(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    if not (interaction.user.voice and interaction.user.voice.channel):
        await _send(interaction, "先にボイスチャンネルに入ってください。", ephemeral=False)
        return

    channel = interaction.user.voice.channel
    state = _sync_in_voice_cache(interaction.guild)
    current_channel = _get_current_bot_voice_channel(interaction.guild)

    if state == VOICE_STATE_RECONNECTING:
        await _send(interaction, "いまボイスチャンネルに接続し直しているところです。少し待ってから、もう一度お試しください。", ephemeral=False)
        return

    if state == VOICE_STATE_CONNECTED:
        if current_channel is not None and getattr(current_channel, "id", None) == channel.id:
            await _send(interaction, "すでにこのボイスチャンネルにいます。", ephemeral=False)
        else:
            current_name = getattr(current_channel, "name", "別のボイスチャンネル")
            await _send(
                interaction,
                f"Botは別のボイスチャンネル『{current_name}』にいるため、移動しません。\n"
                "`/disconnect` で退出させてから、もう一度 `/connect` をお使いください。",
                ephemeral=False,
            )
        return

    # 実切断後の古い待機分は、新規手動接続へ持ち越さない。
    cleanup_guild_playback_state(interaction.guild.id)
    result, _ = await _connect_guild_to_voice_channel(interaction.guild, channel, source="manual_connect")
    if result == "connected":
        await _send(interaction, f"ボイスチャンネル『{channel.name}』に入りました。", ephemeral=False)
    elif result == "already_target":
        await _send(interaction, "すでにこのボイスチャンネルにいます。", ephemeral=False)
    elif result in ("already_other", "reconnecting"):
        await _send(interaction, "いま別の接続処理が進んでいるため、移動しません。", ephemeral=False)
    else:
        await _send(interaction, "ボイスチャンネルに入れませんでした。しばらくしてからもう一度お試しください。", ephemeral=False)


@bot.tree.command(name="disconnect", description="Botをボイスチャンネルから退出させます")
@discord.app_commands.guild_only()
async def slash_disconnect(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    if _guild_has_bot_voice_state(interaction.guild):
        await disconnect_voice(interaction.guild, "manual", interaction)
    else:
        cleanup_guild_playback_state(interaction.guild.id)
        await _send(interaction, "Botはボイスチャンネルにいません。", ephemeral=False)
        await update_bot_presence()



@bot.tree.command(name="skip", description="いま読んでいる、または次に読む1件を飛ばします")
@discord.app_commands.guild_only()
async def slash_skip(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return


    guild_id = interaction.guild.id
    state = _sync_in_voice_cache(interaction.guild)
    vc = interaction.guild.voice_client or in_voice.get(guild_id)

    if state == VOICE_STATE_DISCONNECTED:
        cleanup_guild_playback_state(guild_id)
        await update_bot_presence()
        await _send(interaction, "Botはボイスチャンネルにいません。", ephemeral=False)
        return

    try:
        active_audio = vc.is_playing() or vc.is_paused()
    except Exception:
        active_audio = False

    if active_audio:
        try:
            vc.stop()  # afterコールバック側でキュー先頭削除と次再生を行う
            await _send(interaction, "いま読んでいる分をスキップしました。", ephemeral=False)
        except Exception as e:
            print(f"スキップ失敗: {e}")
            await _send(interaction, "読み上げを止められませんでした。", ephemeral=False)
        return

    q = message_queue.get(guild_id)
    if q:
        skipped_message_id = q[0][0]
        pop_queue_head_if_match(guild_id, skipped_message_id)

        # 音声生成中の先頭項目をスキップした場合は、生成完了側で破棄してから次へ進める。
        if generating_messages.get(guild_id) == skipped_message_id:
            await _send(interaction, "準備中の読み上げをスキップしました。", ephemeral=False)
            return

        await _send(interaction, "次に読む予定の1件をスキップしました。", ephemeral=False)
        await play_next_in_queue(guild_id)
    else:
        await _send(interaction, "スキップする読み上げはありません。", ephemeral=False)



@bot.tree.command(name="skip_queue", description="いま読んでいる分と順番待ちをすべて飛ばします")
@discord.app_commands.guild_only()
async def slash_skip_queue(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    guild_id = interaction.guild.id
    state = _sync_in_voice_cache(interaction.guild)
    vc = interaction.guild.voice_client or in_voice.get(guild_id)

    if state == VOICE_STATE_DISCONNECTED:
        cleanup_guild_playback_state(guild_id)
        await update_bot_presence()
        await _send(interaction, "Botはボイスチャンネルにいません。", ephemeral=False)
        return

    try:
        active_audio = vc.is_playing() or vc.is_paused()
    except Exception:
        active_audio = False

    q = message_queue.get(guild_id) or []
    skipped_count = len(q)
    generating_message_id = generating_messages.get(guild_id)

    if active_audio:
        # 実行時点の待機キューは消すが、現在再生中の先頭だけはafter側に処理させる。
        # これにより /skip_queue 後の新規投稿をafter側が誤って消さない。
        current = current_playing.get(guild_id)
        current_message_id = current.get("message_id") if isinstance(current, dict) else None
        keep_head = []
        if q:
            if current_message_id is None or q[0][0] == current_message_id:
                keep_head = [q[0]]
        message_queue[guild_id] = keep_head
        skipped_count = max(skipped_count, 1)

        try:
            vc.stop()
        except Exception as e:
            print(f"キュー全スキップ中の再生停止失敗: {e}")
            await _send(interaction, "読み上げを止められませんでした。", ephemeral=False)
            return

        await _send(interaction, f"いま読んでいる分と順番待ちをスキップしました。（{skipped_count}件）", ephemeral=False)
        return

    if generating_message_id is not None:
        # 生成中のHTTPリクエスト自体は止めず、キューを空にして生成完了後に破棄させる。
        message_queue[guild_id] = []
        skipped_count = max(skipped_count, 1)
        await _send(interaction, f"準備中の読み上げと順番待ちをスキップしました。（{skipped_count}件）", ephemeral=False)
        return

    if q:
        message_queue[guild_id] = []
        await _send(interaction, f"順番待ちをすべてスキップしました。（{skipped_count}件）", ephemeral=False)
    else:
        await _send(interaction, "スキップする読み上げはありません。", ephemeral=False)

@bot.tree.command(name="set_read_channel", description="読み上げるテキストチャンネルを決めます")
@discord.app_commands.rename(channel="チャンネル")
@discord.app_commands.describe(channel="読み上げるテキストチャンネル")
@discord.app_commands.guild_only()
async def slash_set_read_channel(interaction: discord.Interaction, channel: discord.TextChannel):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    try:
        update_guild_settings(interaction.guild.id, allowed_channel=channel.id)
    except Exception as e:
        print(f"読み上げ対象チャンネルのDB保存に失敗: {e}")
        await _send(interaction, _settings_save_failure_message("読み上げるチャンネルの設定"), ephemeral=False)
        return
    await _send(interaction, f"読み上げるチャンネルを {channel.mention} にしました。", ephemeral=False)


async def _resolve_configured_read_channel(interaction: discord.Interaction, channel_id: int):
    """設定済みチャンネルを確認する。

    戻り値: (channel, status)
    status:
      found       : 存在確認OK
      not_found   : Discord API上で存在しないことを確認
      forbidden   : 権限不足などで確認できない
      different_guild: 取得できたが現在のギルドではない
      unknown     : 一時的なAPIエラーなど
    """
    guild = interaction.guild

    if guild is not None:
        channel = guild.get_channel(channel_id)
        if channel is not None:
            return channel, "found"

    channel = bot.get_channel(channel_id)
    if channel is not None:
        if guild is not None:
            ch_guild = getattr(channel, "guild", None)
            if ch_guild is not None and ch_guild.id != guild.id:
                return None, "different_guild"
        return channel, "found"

    try:
        fetched = await bot.fetch_channel(channel_id)
    except discord.NotFound:
        return None, "not_found"
    except discord.Forbidden:
        return None, "forbidden"
    except discord.HTTPException as e:
        print(f"読み上げ対象チャンネル確認エラー: {e}")
        return None, "unknown"

    if guild is not None:
        ch_guild = getattr(fetched, "guild", None)
        if ch_guild is not None and ch_guild.id != guild.id:
            return None, "different_guild"

    return fetched, "found"


@bot.tree.command(name="show_read_channel", description="読み上げるチャンネルの設定を確認します")
@discord.app_commands.guild_only()
async def slash_show_read_channel(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    settings = get_guild_settings(interaction.guild.id)
    read_channel_id = settings.get("allowed_channel")
    if read_channel_id is None:
        await _send(interaction, "読み上げるチャンネルが設定されていません。`/set_read_channel` で設定してください。", ephemeral=False)
        return

    try:
        channel_id = int(read_channel_id)
    except Exception:
        try:
            update_guild_settings(interaction.guild.id, allowed_channel=None)
        except Exception as e:
            print(f"読み上げチャンネル設定解除のDB保存に失敗: {e}")
            await _send(interaction, _settings_save_failure_message("読み上げるチャンネルの設定"), ephemeral=False)
            return
        await _send(interaction, "チャンネルの設定が壊れていたため、解除しました。`/set_read_channel` で設定し直してください。", ephemeral=False)
        return

    channel, status = await _resolve_configured_read_channel(interaction, channel_id)
    if status == "found" and channel is not None:
        await _send(interaction, f"読み上げるチャンネルは {channel.mention} に設定されています。", ephemeral=False)
        return

    if status == "not_found":
        try:
            update_guild_settings(interaction.guild.id, allowed_channel=None)
        except Exception as e:
            print(f"削除済み読み上げチャンネル設定解除のDB保存に失敗: {e}")
            await _send(interaction, _settings_save_failure_message("読み上げるチャンネルの設定"), ephemeral=False)
            return
        await _send(
            interaction,
            "設定されていたチャンネルが見つからなくなっていたため、設定を解除しました。",
            ephemeral=False,
        )
        return

    if status == "forbidden":
        await _send(
            interaction,
            "設定されているチャンネルを確認できませんでした。Botの権限が足りない可能性があります。\n間違って解除しないよう、設定はそのままにしています。",
            ephemeral=False,
        )
        return

    await _send(
        interaction,
        "チャンネルが削除されたかどうか確認できませんでした。設定はそのままにしています。",
        ephemeral=False,
    )



def _format_engine_display() -> str:
    """Engine URLをDiscordでリンク化されにくい表示へ変換する。"""
    value = str(AIVIS_API_URL).strip().rstrip("/")
    value = re.sub(r"^https?://", "", value)
    if value.startswith("127.0.0.1:"):
        value = "localhost:" + value.split(":", 1)[1]
    return value or "localhost:10101"


async def _get_read_channel_status_text(interaction: discord.Interaction) -> str:
    """読み上げ対象チャンネルの表示テキストを返す。/status系では設定解除しない。"""
    if interaction.guild is None:
        return "未設定"
    settings = get_guild_settings(interaction.guild.id)
    read_channel_id = settings.get("allowed_channel")
    if read_channel_id is None:
        return "未設定"
    try:
        channel_id = int(read_channel_id)
        channel, status = await _resolve_configured_read_channel(interaction, channel_id)
        if status == "found" and channel is not None:
            return getattr(channel, "mention", f"ID:{channel_id}")
        if status == "not_found":
            return "存在しない可能性あり（/show_read_channelで解除確認可）"
        if status == "forbidden":
            return "確認不可（権限不足の可能性）"
        return "確認不可"
    except Exception:
        return "設定値不正"


async def _get_aivis_status_text() -> str:
    try:
        speakers = await asyncio.to_thread(adapter.get_speakers)
        return f"OK（話者 {len(speakers)}件）" if isinstance(speakers, list) else "OK"
    except Exception as e:
        print(f"Aivis状態確認エラー: {e}")
        return "NG"


def _get_bot_display_name(interaction: discord.Interaction | None = None) -> str:
    """サーバー内ニックネームを優先してBot表示名を返す。"""
    try:
        if interaction is not None and interaction.guild is not None and bot.user is not None:
            member = interaction.guild.get_member(bot.user.id)
            if member is not None:
                return member.display_name
            me = getattr(interaction.guild, "me", None)
            if me is not None:
                return me.display_name
    except Exception:
        pass

    user = getattr(bot, "user", None)
    if user is not None:
        return getattr(user, "display_name", None) or getattr(user, "global_name", None) or getattr(user, "name", None) or "読み上げBot"
    return "読み上げBot"


def _voice_status_display(guild: discord.Guild):
    state = get_guild_voice_connection_state(guild)
    vc = getattr(guild, "voice_client", None)
    channel = _get_current_bot_voice_channel(guild)
    if state == VOICE_STATE_CONNECTED:
        return "接続中", getattr(channel, "name", "不明") if channel is not None else "不明", _format_vc_ping(vc)
    if state == VOICE_STATE_RECONNECTING:
        return "再接続中", getattr(channel, "name", "不明") if channel is not None else "不明", "測定中"
    return "未接続", "未接続", "未接続"


def _global_dict_status_detail_text() -> str:
    if not global_replacement_loaded:
        detail = f"（{global_replacement_load_error}）" if global_replacement_load_error else ""
        return f"読み込めていません{detail}"
    version = global_replacement_meta.get("version") or global_replacement_meta.get("generated_at") or "unknown"
    return f"{len(global_replacement_map)}件（版 {version}）"


def _auto_connect_status_detail(guild: discord.Guild, settings: dict) -> tuple[str, str]:
    channel_id = settings.get("auto_connect_channel_id")
    if channel_id is None:
        return "未設定", "未設定"
    state_text = "オン" if settings.get("auto_connect_enabled") else "オフ"
    channel = _resolve_auto_connect_channel(guild, settings)
    if channel is None:
        return state_text, "見つかりません（設定し直してください）"
    if not _bot_can_use_voice_channel(guild, channel):
        return state_text, f"{channel.name}（権限が足りません）"
    return state_text, channel.name


@bot.tree.command(name="status", description="Botの状態を短く表示します")
@discord.app_commands.guild_only()
async def slash_status(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    guild_id = interaction.guild.id
    settings = get_guild_settings(guild_id)
    vc_status, _, vc_latency = _voice_status_display(interaction.guild)
    vc_text = f"{vc_status} / VC {vc_latency}" if vc_status == "接続中" else vc_status
    queue_count = len(message_queue.get(guild_id, []))
    read_channel_text = await _get_read_channel_status_text(interaction)
    aivis_status = await _get_aivis_status_text()

    lines = [
        f"**{_get_bot_display_name(interaction)} Status**",
        f"Bot: {vc_text} / Gateway {_format_gateway_ping()}",
        f"読み上げ: Queue {queue_count} / {read_channel_text} / ユーザー辞書 {len(replacement_map)} / 上限 {settings['message_limit']}",
        f"Aivis: {aivis_status} / {settings['speaker_name']}・{settings['style_name']}",
        f"Engine URL: {_format_engine_display()}",
    ]
    await _send_long(interaction, "\n".join(lines), ephemeral=False)


@bot.tree.command(name="status_detail", description="Botの状態を詳しく表示します")
@discord.app_commands.guild_only()
async def slash_status_detail(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    guild_id = interaction.guild.id
    settings = get_guild_settings(guild_id)
    vc_status, vc_name, vc_latency = _voice_status_display(interaction.guild)
    queue_count = len(message_queue.get(guild_id, []))
    read_channel_text = await _get_read_channel_status_text(interaction)
    aivis_status = await _get_aivis_status_text()
    auto_state, auto_channel = _auto_connect_status_detail(interaction.guild, settings)

    lines = [
        f"**{_get_bot_display_name(interaction)} Status Detail**",
        "",
        "**Bot状態**",
        f"VC接続: {vc_status}",
        f"現在のVC: {vc_name}",
        f"VC遅延: {vc_latency}",
        f"Gateway遅延: {_format_gateway_ping()}",
        "",
        "**読み上げ**",
        f"キュー数: {queue_count}件",
        f"読み上げチャンネル: {read_channel_text}",
        f"文字数上限: {settings['message_limit']}文字",
        f"ユーザー辞書: {len(replacement_map)}件",
        f"グローバル辞書: {_global_dict_status_detail_text()}",
        "",
        "**自動接続**",
        f"状態: {auto_state}",
        f"設定チャンネル: {auto_channel}",
        "",
        "**AivisSpeech**",
        f"応答: {aivis_status}",
        f"Engine URL: {_format_engine_display()}",
        f"話者: {settings['speaker_name']} / {settings['style_name']}",
        f"Speaker ID: {settings['speaker']}",
        "",
        "**音声設定**",
        f"speedScale: {AIVIS_SPEED_SCALE}",
        f"pitchScale: {AIVIS_PITCH_SCALE}",
        f"intonationScale: {AIVIS_INTONATION_SCALE}",
        f"tempoDynamicsScale: {AIVIS_TEMPO_DYNAMICS_SCALE}",
        f"volumeScale: {AIVIS_VOLUME_SCALE}",
    ]
    await _send_long(interaction, "\n".join(lines), ephemeral=False)


@bot.tree.command(name="set_limit", description="1回に読み上げる文字数の上限を決めます（50〜1000）")
@discord.app_commands.rename(limit="文字数")
@discord.app_commands.describe(limit="1回に読み上げる文字数の上限（50〜1000）")
@discord.app_commands.guild_only()
async def slash_set_limit(interaction: discord.Interaction, limit: int):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    if not (50 <= int(limit) <= 1000):
        await _send(interaction, "文字数の上限は50〜1000で指定してください。初期値は200文字です。", ephemeral=False)
        return

    try:
        settings = update_guild_settings(interaction.guild.id, message_limit=int(limit))
    except Exception as e:
        print(f"読み上げ文字数上限のDB保存に失敗: {e}")
        await _send(interaction, _settings_save_failure_message("文字数上限"), ephemeral=False)
        return
    await _send(interaction, f"1回に読み上げる文字数の上限を {settings['message_limit']} 文字にしました。", ephemeral=False)


# ==== 自動接続 ====
auto_connect_group = discord.app_commands.Group(
    name="auto_connect",
    description="固定したボイスチャンネルへの自動接続を設定します",
    guild_only=True,
)


def _resolve_auto_connect_channel(guild: discord.Guild, settings: dict):
    channel_id = settings.get("auto_connect_channel_id")
    if channel_id is None:
        return None
    try:
        channel = guild.get_channel(int(channel_id))
    except Exception:
        channel = None
    if channel is None or isinstance(channel, discord.StageChannel) or not isinstance(channel, discord.VoiceChannel):
        return None
    return channel


async def _send_auto_connect_enabled_result(interaction: discord.Interaction, channel, *, prefix: str):
    guild = interaction.guild
    state = _sync_in_voice_cache(guild)
    current_channel = _get_current_bot_voice_channel(guild)

    if state == VOICE_STATE_CONNECTED:
        if current_channel is not None and getattr(current_channel, "id", None) == channel.id:
            await _send(interaction, f"{prefix}Botはすでに『{channel.name}』にいます。", ephemeral=False)
        else:
            await _send(interaction, f"{prefix}いまは別のボイスチャンネルにいるため、移動しません。", ephemeral=False)
        return
    if state == VOICE_STATE_RECONNECTING:
        await _send(interaction, f"{prefix}いまは接続し直しているところなので、移動しません。", ephemeral=False)
        return

    if _human_count(channel) <= 0:
        await _send(interaction, f"{prefix}最初の1人が入ったときに、Botも入ります。", ephemeral=False)
        return

    result, _ = await _connect_guild_to_voice_channel(guild, channel, source="auto_connect_command")
    if result == "connected":
        await _send(interaction, f"{prefix}いま『{channel.name}』に入りました。", ephemeral=False)
    elif result == "already_target":
        await _send(interaction, f"{prefix}Botはすでに『{channel.name}』にいます。", ephemeral=False)
    elif result == "already_other":
        await _send(interaction, f"{prefix}いまは別のボイスチャンネルにいるため、移動しません。", ephemeral=False)
    elif result == "reconnecting":
        await _send(interaction, f"{prefix}いまは接続し直しているところなので、移動しません。", ephemeral=False)
    else:
        await _send(interaction, f"{prefix}ただし、いま入ることはできませんでした。", ephemeral=False)


@auto_connect_group.command(name="set", description="自動で入るボイスチャンネルを決めます")
@discord.app_commands.rename(channel="ボイスチャンネル")
@discord.app_commands.describe(channel="自動で入るボイスチャンネル")
async def slash_auto_connect_set(interaction: discord.Interaction, channel: discord.VoiceChannel):
    await _defer_once(interaction, ephemeral=False)
    if not await _require_guild_context(interaction):
        return
    if isinstance(channel, discord.StageChannel):
        await _send(interaction, "ステージチャンネルは設定できません。通常のボイスチャンネルを選んでください。", ephemeral=False)
        return
    if getattr(getattr(channel, "guild", None), "id", None) != interaction.guild.id:
        await _send(interaction, "このサーバーのボイスチャンネルを選んでください。", ephemeral=False)
        return
    if not _bot_can_use_voice_channel(interaction.guild, channel):
        await _send(interaction, f"Botが『{channel.name}』に入れないため、設定しませんでした。Botの権限を確認してください。", ephemeral=False)
        return

    try:
        update_guild_settings(
            interaction.guild.id,
            auto_connect_channel_id=channel.id,
            auto_connect_enabled=True,
        )
    except Exception as e:
        print(f"自動接続設定のDB保存に失敗: {e}")
        await _send(interaction, _settings_save_failure_message("自動接続の設定"), ephemeral=False)
        return

    _seed_auto_connect_membership(interaction.guild, channel)
    prefix = f"自動で入るチャンネルを『{channel.name}』にして、設定をオンにしました。"
    await _send_auto_connect_enabled_result(interaction, channel, prefix=prefix)


@auto_connect_group.command(name="enable", description="自動で入る設定をオンにします")
async def slash_auto_connect_enable(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)
    if not await _require_guild_context(interaction):
        return

    current = get_guild_settings(interaction.guild.id)
    if current.get("auto_connect_channel_id") is None:
        await _send(interaction, "自動で入るチャンネルが決まっていません。先に `/auto_connect set` で設定してください。", ephemeral=False)
        return
    channel = _resolve_auto_connect_channel(interaction.guild, current)
    if channel is None:
        await _send(interaction, "設定されていたチャンネルが見つかりません。`/auto_connect set` で設定し直してください。", ephemeral=False)
        return
    if not _bot_can_use_voice_channel(interaction.guild, channel):
        await _send(interaction, f"Botが『{channel.name}』に入れないため、オンにできませんでした。Botの権限を確認してください。", ephemeral=False)
        return

    try:
        update_guild_settings(interaction.guild.id, auto_connect_enabled=True)
    except Exception as e:
        print(f"自動接続有効化のDB保存に失敗: {e}")
        await _send(interaction, _settings_save_failure_message("自動接続の設定"), ephemeral=False)
        return

    _seed_auto_connect_membership(interaction.guild, channel)
    await _send_auto_connect_enabled_result(interaction, channel, prefix="自動で入る設定をオンにしました。")


@auto_connect_group.command(name="disable", description="自動で入る設定をオフにします")
async def slash_auto_connect_disable(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)
    if not await _require_guild_context(interaction):
        return

    current = get_guild_settings(interaction.guild.id)
    if current.get("auto_connect_channel_id") is None:
        await _send(interaction, "自動で入るチャンネルがまだ設定されていません。`/auto_connect set` で設定してください。", ephemeral=False)
        return
    try:
        update_guild_settings(interaction.guild.id, auto_connect_enabled=False)
    except Exception as e:
        print(f"自動接続無効化のDB保存に失敗: {e}")
        await _send(interaction, _settings_save_failure_message("自動接続の設定"), ephemeral=False)
        return

    await _send(interaction, "自動で入る設定をオフにしました。設定したチャンネルは残しています。いまボイスチャンネルにいる場合も、そのままです。", ephemeral=False)


bot.tree.add_command(auto_connect_group)


# ==== 読み上げ辞書 ====

@bot.tree.command(name="add_dict", description="言葉の読み方を登録します")
@discord.app_commands.rename(original="言葉", replacement="読み方")
@discord.app_commands.describe(original="読み方を登録したい言葉", replacement="その言葉をどう読ませるか")
@discord.app_commands.guild_only()
async def slash_add_dict(interaction: discord.Interaction, original: str, replacement: str):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    original = original.strip()
    replacement = replacement.strip()
    if not original or not replacement:
        await _send(interaction, "登録する言葉と読み方の両方を入力してください。", ephemeral=False)
        return

    length_error = _validate_dictionary_entry_lengths(original, replacement)
    if length_error:
        await _send(interaction, length_error, ephemeral=False)
        return

    existing = replacement_map.get(original)
    if existing is not None:
        if existing == replacement:
            await _send(interaction, f"すでに同じ内容で登録されています：『{_shorten_dict_display(original)}』→『{_shorten_dict_display(replacement)}』", ephemeral=False)
            return

        view = DictOverwriteConfirmView(
            author_id=interaction.user.id,
            original=original,
            existing=existing,
            replacement=replacement,
            timeout=60,
        )
        msg = await interaction.followup.send(
            _build_overwrite_confirm_message(original, existing, replacement),
            view=view,
            ephemeral=False,
            wait=True,
        )
        view.message = msg
        return

    replacement_map[original] = replacement
    if not save_replacement_map():
        replacement_map.pop(original, None)
        await _send(interaction, _dictionary_save_failure_message(), ephemeral=False)
        return

    await _send_long(interaction, f"読み方を登録しました：『{_shorten_dict_display(original)}』→『{_shorten_dict_display(replacement)}』", ephemeral=False)




@bot.tree.command(name="remove_dict", description="登録した読み方を削除します")
@discord.app_commands.rename(original="言葉")
@discord.app_commands.describe(original="登録を削除したい言葉")
@discord.app_commands.guild_only()
async def slash_remove_dict(interaction: discord.Interaction, original: str):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    if original in replacement_map:
        previous = replacement_map[original]
        del replacement_map[original]
        if not save_replacement_map():
            replacement_map[original] = previous
            await _send(interaction, _dictionary_save_failure_message(), ephemeral=False)
            return
        await _send(interaction, f"『{_shorten_dict_display(original)}』の読み方の登録を削除しました。", ephemeral=False)
    else:
        await _send(interaction, f"『{_shorten_dict_display(original)}』は登録されていません。", ephemeral=False)


@bot.tree.command(name="list_dict", description="登録した読み方を一覧で表示します")
@discord.app_commands.guild_only()
async def slash_list_dict(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    if not replacement_map:
        await _send(interaction, "登録されている読み方はありません。", ephemeral=False)
    else:
        replacements = "\n".join([f"『{k}』 → 『{v}』" for k, v in replacement_map.items()])
        await _send_long(interaction, f"登録されている読み方（{len(replacement_map)}件）：\n{replacements}", ephemeral=False)



@bot.tree.command(name="list_global_dict", description="はじめから入っている辞書を表示します")
@discord.app_commands.guild_only()
async def slash_list_global_dict(interaction: discord.Interaction):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    if not global_replacement_loaded:
        detail = f"（{global_replacement_load_error}）" if global_replacement_load_error else ""
        await _send(interaction, f"グローバル辞書を読み込めていません。{detail}", ephemeral=False)
        return

    if not global_replacement_map:
        await _send(interaction, "グローバル辞書は読み込めていますが、中身が空です。", ephemeral=False)
        return

    view = GlobalDictFullListView(author_id=interaction.user.id, timeout=60)
    msg = await interaction.followup.send(
        _build_global_dict_preview_text(),
        view=view,
        ephemeral=False,
        wait=True,
    )
    view.message = msg


@bot.tree.command(name="search_global_dict", description="はじめから入っている辞書を検索します")
@discord.app_commands.rename(query="検索する言葉")
@discord.app_commands.describe(query="はじめから入っている辞書を探す言葉")
@discord.app_commands.guild_only()
async def slash_search_global_dict(interaction: discord.Interaction, query: str):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return

    query = query.strip()
    if not query:
        await _send(interaction, "検索する言葉を入力してください。", ephemeral=False)
        return

    if not global_replacement_loaded:
        detail = f"（{global_replacement_load_error}）" if global_replacement_load_error else ""
        await _send(interaction, f"グローバル辞書を読み込めていません。{detail}", ephemeral=False)
        return

    if not global_replacement_map:
        await _send(interaction, "グローバル辞書は読み込めていますが、中身が空です。", ephemeral=False)
        return

    q_lower = query.lower()
    matches = [
        (k, v)
        for k, v in global_replacement_map.items()
        if q_lower in k.lower() or q_lower in v.lower()
    ]

    if not matches:
        await _send(interaction, f"『{_shorten_dict_display(query)}』に一致する登録はありません。", ephemeral=False)
        return

    max_show = GLOBAL_DICT_SEARCH_MAX_RESULTS
    lines = [f"検索結果：{len(matches)}件"]
    for k, v in matches[:max_show]:
        lines.append(_format_dict_entry(k, v))
    if len(matches) > max_show:
        lines.append(f"...ほか {len(matches) - max_show} 件。多いので、検索する言葉をもう少し絞ってください。")

    await _send_long(interaction, "\n".join(lines), ephemeral=False)




@bot.tree.command(name="search_dict", description="登録した読み方を検索します")
@discord.app_commands.rename(query="検索する言葉")
@discord.app_commands.describe(query="登録した読み方を探す言葉")
@discord.app_commands.guild_only()
async def slash_search_dict(interaction: discord.Interaction, query: str):
    await _defer_once(interaction, ephemeral=False)

    if not await _require_guild_context(interaction):
        return
    query = query.strip()
    if not query:
        await _send(interaction, "検索する言葉を入力してください。", ephemeral=False)
        return

    q_lower = query.lower()
    matches = [
        (k, v)
        for k, v in replacement_map.items()
        if q_lower in k.lower() or q_lower in v.lower()
    ]

    if not matches:
        await _send(interaction, f"『{_shorten_dict_display(query)}』に一致する登録はありません。", ephemeral=False)
        return

    max_show = 20
    lines = [f"検索結果：{len(matches)}件"]
    for k, v in matches[:max_show]:
        lines.append(f"『{k}』 → 『{v}』")
    if len(matches) > max_show:
        lines.append(f"...ほか {len(matches) - max_show} 件")

    await _send_long(interaction, "\n".join(lines), ephemeral=False)



# ========== 終了処理 ==========
def on_exit():
    # JSONは変更時のみ安全保存する。終了時は破損リスクを避けるため保存しない。
    cleanup_temp_files()
    print("Temp cleaned on exit.")

atexit.register(on_exit)


# ========== 音声（davey）の版の確認 ==========
# discord.py 2.7.1 の voice 追加依存は `davey>=0.1.0`（上限なし）なので、新しく導入すると davey 0.2.0 が入る。
# 2.7.1 は davey 0.2.0 に対応しておらず、音声が暗号化されないまま送られ、Discord上で音が聞こえなくなる。
# 0.1.5: 実運用で読み上げが問題なく動いている版。0.1.6: 要件ファイルで固定している版。
VERIFIED_DAVEY_VERSIONS = ("0.1.5", "0.1.6")


def davey_version_warning(installed):
    """davey の版が確認済みでなければ、利用者向けの警告文を返す。確認済みなら None。"""
    if installed is None:
        return (
            "davey が見つかりません。音声が使えないことがあります。"
            "`pip install davey==0.1.6` で確認済みの版を入れてください。"
        )
    if installed in VERIFIED_DAVEY_VERSIONS:
        return None
    return (
        f"davey {installed} は動作確認をしていない版です。"
        "discord.py 2.7.1 では、davey 0.2.0 以降だと音声が暗号化されず、Discord上で音が聞こえなくなることがあります。"
        "`pip install davey==0.1.6` で確認済みの版に固定してください。"
    )


def _installed_davey_version():
    import importlib.metadata
    try:
        return importlib.metadata.version("davey")
    except importlib.metadata.PackageNotFoundError:
        return None
    except Exception:
        return None


# ========== 実行 ==========
# token.txt（同じフォルダ）にBotトークンを1行で保存してください。
# ※ 配布用ファイルにトークンを直書きしないための安全策です。
TOKEN_PATH = BASE_DIR / "token.txt"
try:
    TOKEN = TOKEN_PATH.read_text(encoding="utf-8").strip()
except FileNotFoundError:
    TOKEN = None

if not TOKEN or TOKEN == "TOKEN":
    raise RuntimeError("token.txt が見つからないか、Botトークンが未設定です。token.txt にトークンを1行で入れてください。")

if __name__ == "__main__":
    print(startup_version_line())
    _davey_warning = davey_version_warning(_installed_davey_version())
    if _davey_warning:
        print(f"【警告】{_davey_warning}")
    bot.run(TOKEN)
