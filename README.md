# 読み上げBot（個人制作・非公式）

Discord のテキストチャンネルに書いた文字を、AivisSpeech Engine の声でボイスチャンネルに読み上げる Bot です。
自分の Windows 11 の PC で動かします（Python 製）。個人が無償・無保証で公開しています。

A personal, unofficial text-to-speech bot for Discord that works with AivisSpeech Engine (Windows 11, Python). Provided free of charge and without warranty.

## 非公式です

この Bot は、Aivis Project および Discord Inc. の公式の配布物ではありません。どちらからも、承認、提携、保証を受けたものではありません。
この Bot についての問い合わせを、Aivis Project や Discord Inc. へ送らないでください。

## 使い方

導入手順、コマンド一覧、困ったときの対処は、Web サイトにあります。

- 導入手順・コマンド・サポート: https://docs.hoshino-umika.com/

動かすには、自分の PC で、この Bot と AivisSpeech Engine の両方を起動しておく必要があります。Discord に招待するだけでは動きません。

## ダウンロード

zip は、このリポジトリの Releases からダウンロードできます。同じ内容は、[`v0.3.7.4/`](v0.3.7.4/) フォルダにもあります。

| 版 | 内容 |
|---|---|
| v0.3.7.4 | 読み上げの音が約1秒遅れて聞こえることがある点の修正、通知（メンション）が飛ばないようにする直し、プロキシを通さずに AivisSpeech へつなぐ直しなど。はじめから入っている辞書は 1,906 件 |

zip の SHA-256: `d7c62c1ac0e05e2dc07efb6bb144c13b823b12b1c6b705feddf821038ae4ec70`（`tts-bot-v0.3.7.4.zip`。Releases に、`.sha256` ファイルも添付します）

これまでの変更は、[`v0.3.7.4/CHANGELOG.txt`](v0.3.7.4/CHANGELOG.txt) にあります。

## ライセンス

- Bot 本体と付属の文書: MIT License（[`LICENSE`](LICENSE)）
- グローバル辞書（`global_replacement.db`、`GLOBAL_DICTIONARY_SOURCES.csv`）: CC0 1.0 Universal
- AivisSpeech、音声モデル、Discord、Python、FFmpeg などの外部のソフトウェア、サービス、モデルには、それぞれの提供元が定める条件が適用されます。読み上げた音声を配信や動画で使う場合は、使った音声モデルの利用条件を確認してください。

グローバル辞書は、読み上げを正確にするためのものです。名称の権利者（またはその代理の方）で、辞書から外してほしい語がある場合は、contact@twilight-relay.com へご連絡ください。権利者であることを確認できた場合は、次の版で外します。権利者以外の方からのご依頼には、対応できません。

詳しくは、[`v0.3.7.4/LICENSE_SCOPE.txt`](v0.3.7.4/LICENSE_SCOPE.txt) と [`v0.3.7.4/THIRD_PARTY_NOTICES.txt`](v0.3.7.4/THIRD_PARTY_NOTICES.txt) を確認してください。

## 連絡先

お問い合わせ: contact@twilight-relay.com

個人で運営しているため、返信や対応をお約束できません。
