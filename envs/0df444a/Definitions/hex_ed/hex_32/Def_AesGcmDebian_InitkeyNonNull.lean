-- Prove2me | Definitions.hex_ed.hex_32.Def_AesGcmDebian_InitkeyNonNull
-- name    : AesGcmDebian_InitkeyNonNull
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T21:41:00.607634+00:00
-- url     : https://prove2.me/theorems/ed32736e-d3fc-5393-b46d-ddf96bffe521
-- title:
--   The provider's initkey with a non-null key — provInitkeySpec with key ≠ 0 and ctx + 704 ≠ 0, and ProvOk over it
-- statement:
--   `provInitkeyNonNullSpec PRep pl` is the contract `provInitkeySpec PRep pl` of the bundle `AesGcmDebian_Spec` for `armv8_aes_gcm_initkey(ctx, key, keylen)`, with two more conditions in the precondition: the key pointer `key` (`x1`) is nonzero, and so is $ctx + 704$ (`x0` + 704), the address of the context's `AES_KEY` key schedule. The postcondition, the ghost value and the 4176-byte stack frame are those of `provInitkeySpec`. `ProvOkNonNull PRep` is `ProvOk PRep` with `provInitkeyNonNullSpec` in place of `provInitkeySpec`: `armv8_aes_gcm_initkey` (`internalOk`), `ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update` (`internalOk`), `ossl_gcm_cipher_final` and `ossl_gcm_one_shot` meet their contracts over `PRep`.
--
--   **Why.** `provInitkeySpec` allowed a null `key`, and with it the mission's goal as first published (since deprecated) is false. The table is `cipher_aes_gcm_hw_armv8.inc` lines 96–103: “static const PROV_GCM_HW armv8_aes_gcm = { armv8_aes_gcm_initkey, ossl_gcm_setiv, ossl_gcm_aad_update, generic_aes_gcm_cipher_update, ossl_gcm_cipher_final, ossl_gcm_one_shot };”. Its initkey, lines 79–93: “static int armv8_aes_gcm_initkey(PROV_GCM_CTX *ctx, const unsigned char *key, size_t keylen) { PROV_AES_GCM_CTX *actx = (PROV_AES_GCM_CTX *)ctx; AES_KEY *ks = &actx->ks.ks; if (AES_UNROLL12_EOR3_CAPABLE) { GCM_HW_SET_KEY_CTR_FN(ks, aes_v8_set_encrypt_key, aes_v8_encrypt, aes_v8_ctr32_encrypt_blocks_unroll12_eor3); } else { GCM_HW_SET_KEY_CTR_FN(ks, aes_v8_set_encrypt_key, aes_v8_encrypt, aes_v8_ctr32_encrypt_blocks); } return 1; }”, with `ciphercommon_gcm.h` lines 119–123: “#define GCM_HW_SET_KEY_CTR_FN(ks, fn_set_enc_key, fn_block, fn_ctr) fn_set_enc_key(key, keylen * 8, ks); CRYPTO_gcm128_init(&ctx->gcm, ks, (block128_f)fn_block); ctx->ctr = (ctr128_f)fn_ctr; ctx->key_set = 1;”. It ignores the value `aes_v8_set_encrypt_key` returns. In Debian's code that function returns $-1$ at once, writing nothing, when the key pointer or the schedule pointer is zero (the third conjunct of the `aes_v8_set_encrypt_key` milestone). The engine then keeps whatever key schedule the context held, while `provInitkeySpec`'s postcondition says it represents `GcmAbs.keyed key`; the model admits address 0 as ordinary memory, so key bytes can be readable there. Run on the semantics, an initkey with `key` $= 0$ on a context keyed by $k_0$, with other key bytes $k_1$ at address 0, then setiv and an encrypting final, writes the tag of $k_0$, not that of $k_1$. Every caller passes a non-null key: the one call of `hw->setkey` is in `gcm_init`, `ciphercommon_gcm.c` lines 79 and 84, “if (key != NULL) {” and “if (!ctx->hw->setkey(ctx, key, ctx->keylen))”, and the context is a heap object.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/ciphercommon_gcm.c lines 79–87 (the one call of hw->setkey), cipher_aes_gcm_hw_armv8.inc lines 79–93 (armv8_aes_gcm_initkey) and 96–103 (the table armv8_aes_gcm) and ciphercommon_gcm.h lines 119–123 (GCM_HW_SET_KEY_CTR_FN)

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

/-!
# The provider's `initkey` with a non-null key and key schedule

`provInitkeySpec` (bundle `AesGcmDebian_Spec`) does not ask the key pointer `key` (`x1`) or the address
`ctx + 704` of the context's AES key schedule to be nonzero. Debian's compiled `armv8_aes_gcm_initkey`
passes both to `aes_v8_set_encrypt_key`, which returns `-1` at once and writes nothing when either is
zero, and `initkey` ignores that return value; the engine is then not keyed by `key`. The one caller,
`gcm_init` in `ciphercommon_gcm.c`, calls `hw->setkey` only when `key != NULL`.
`provInitkeyNonNullSpec` is `provInitkeySpec` with the two conditions added to the precondition, and
`ProvOkNonNull` is `ProvOk` with `provInitkeyNonNullSpec` in place of `provInitkeySpec`.
-/

namespace AesGcmDebian

open Arm64 Arm64.Obj

/-- `provInitkeySpec PRep pl` with the key pointer and the key-schedule address nonzero: the
precondition adds `x1 ≠ 0` and `x0 + 704 ≠ 0` (the address of the context's `AES_KEY`, which
`armv8_aes_gcm_initkey` passes to `aes_v8_set_encrypt_key`); the postcondition is unchanged. -/
def provInitkeyNonNullSpec (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 32) :=
  { provInitkeySpec PRep pl with
    pre := fun g s0 =>
      ⌜s0.readReg64 .x1 ≠ 0 ∧ s0.readReg64 .x0 + 704#64 ≠ 0⌝ ∗ (provInitkeySpec PRep pl).pre g s0 }

/-- `ProvOk PRep` with `provInitkeyNonNullSpec` in place of `provInitkeySpec`: `armv8_aes_gcm_initkey`,
`ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final` and
`ossl_gcm_one_shot` meet their contracts. -/
def ProvOkNonNull (PRep : ProvRep) : Prop :=
  internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" (provInitkeyNonNullSpec PRep) ∧
  publicOk "ossl_gcm_setiv" (provSetivSpec PRep) ∧
  publicOk "ossl_gcm_aad_update" (provAadSpec PRep) ∧
  internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" (provUpdateSpec PRep) ∧
  publicOk "ossl_gcm_cipher_final" (provFinalSpec PRep) ∧
  publicOk "ossl_gcm_one_shot" (provOneShotSpec PRep)

end AesGcmDebian


