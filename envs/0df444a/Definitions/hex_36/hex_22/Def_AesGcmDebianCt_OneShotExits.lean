-- Prove2me | Definitions.hex_36.hex_22.Def_AesGcmDebianCt_OneShotExits
-- name    : AesGcmDebianCt_OneShotExits
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T08:51:58.395642+00:00
-- url     : https://prove2.me/theorems/36227ee5-e350-57f1-a58f-9220f9954927
-- title:
--   Constant time at a call for Debian OpenSSL's AArch64 AES-GCM: ossl_gcm_one_shot's post-condition on its failure exits
-- statement:
--   A corrected post-condition for `ossl_gcm_one_shot`, built on bundle `AesGcmDebianCt_Calls`.
--
--   **Why.** `oneShotBack` (bundle `AesGcmDebianCt_Calls`) gives back the 88 parameter bytes `q` with `taglenOf q = 16` on every return. `ossl_gcm_one_shot` (`ciphercommon_gcm_hw.c`, lines 50–68, sheet 9) is “if (!ctx->hw->aadupdate(ctx, aad, aad_len)) goto err; if (!ctx->hw->cipherupdate(ctx, in, in_len, out)) goto err; ctx->taglen = GCM_TAG_MAX_SIZE;”: when the AAD update or the cipher update fails, it returns before the store, and Debian's compiled code does the same (the two `cbz w0` after the calls branch past the store of `taglen`). The parameter bytes then come back as they were at entry, with whatever `taglen` they had; `provOneShotPre` does not fix it. These exits can be reached under the precondition: `EngOk` does not bound the context's length counters, and with a nonzero message length `CRYPTO_gcm128_aad` returns $-2$.
--
--   **The definitions.**
--   - `oneShotBackExits pl c q eb' y u x` is `oneShotBack pl c q eb' y u x` with `taglenOf q = 16 ∨ q = pm` in place of `taglenOf q = 16`, where `pm` is the ghost value's parameter bytes at entry: 88 parameter bytes `q` with the `enc` bit as at entry and either `taglen` 16 or all 88 bytes as at entry, `libctx` and `hw` at `ctx + 232` unchanged, the engine (`provEng`), the AAD and the input unchanged, `y` written at `out` (at `in` in place), `u` at `tag`, the capability word unchanged, and the 4320-byte stack frame.
--   - `provOneShotExitsPost pl` is `provOneShotPost pl` with `oneShotBackExits` in place of `oneShotBack`: in each run `oneShotBackExits` holds of the return state's memory together with the library's data objects and the caller's frame, and the two runs' engine bytes have the same public part (`engPubBytes`). Nothing is said about the return value (the verdict when decrypting).
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/ciphercommon_gcm_hw.c lines 50-68 (ossl_gcm_one_shot: the two failure exits return before ctx->taglen = GCM_TAG_MAX_SIZE)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

/-!
# `ossl_gcm_one_shot`'s post-condition on its failure exits

`oneShotBack` (bundle `AesGcmDebianCt_Calls`) gives back the 88 parameter bytes `q` with
`taglenOf q = 16`. Debian's compiled `ossl_gcm_one_shot` (`ciphercommon_gcm_hw.c`) returns early,
before the store `ctx->taglen = GCM_TAG_MAX_SIZE`, when `hw->aadupdate` or `hw->cipherupdate` fails,
and then gives the parameter bytes back as they were at entry. `oneShotBackExits` is `oneShotBack`
with `taglenOf q = 16 ∨ q = pm` in place of `taglenOf q = 16`, and `provOneShotExitsPost` is
`provOneShotPost` with `oneShotBackExits` in place of `oneShotBack`.
-/

namespace AesGcmDebianCt

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes bytesIn ioPost)

/-- `oneShotBack` with `taglenOf q = 16 ∨ q = pm` in place of `taglenOf q = 16`: the parameter bytes
`q` (88, the `enc` bit as at entry, and either `taglen` 16 or all 88 bytes as at entry), `lc ++ hw` at
`ctx + 232` unchanged, the engine (`provEng`), the AAD and the input unchanged, `y` at `out` (at `in`
in place), `u` at `tag`, the capability word unchanged, and the stack frame. -/
def oneShotBackExits (pl : Placement) (c : State) (q eb' y u : List (BitVec 8)) :
    OneShotGhost → SepProp
  | (pm, lc, _, ro, a, io, x, _, _, ca, cap) =>
    ⌜q.length = 88 ∧ encBit q = encBit pm ∧ (taglenOf q = 16 ∨ q = pm) ∧ y.length = x.length ∧
        u.length = 16⌝ ∗
      (c.readReg64 .x0 ↦ₛ q) ∗ ((c.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
      provEng pl (c.readReg64 .x0) eb' ∗ bytesIn ro (c.readReg64 .x1) a ∗
      ioPost io (c.readReg64 .x3) (c.readReg64 .x5) x y ∗ (c.readReg64 .x6 ↦ₛ u) ∗
      armcapRes pl ca cap ∗ stackFrame c 4320

/-- `provOneShotPost` with `oneShotBackExits` in place of `oneShotBack`: in each run
`oneShotBackExits`, with the same public engine bytes in the two runs. The result is secret. -/
def provOneShotExitsPost (pl : Placement) : CallPost OneShotGhost
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ q₁ q₂ eb₁ eb₂ y₁ y₂ u₁ u₂ : List (BitVec 8), engPubBytes eb₁ = engPubBytes eb₂ ∧
      Returns pl (oneShotBackExits pl c₁ q₁ eb₁ y₁ u₁ x₁) F₁ f₁ ∧
      Returns pl (oneShotBackExits pl c₂ q₂ eb₂ y₂ u₂ x₂) F₂ f₂

end AesGcmDebianCt


