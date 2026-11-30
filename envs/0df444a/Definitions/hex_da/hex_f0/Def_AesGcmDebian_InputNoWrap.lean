-- Prove2me | Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
-- name    : AesGcmDebian_InputNoWrap
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T11:03:13.70533+00:00
-- url     : https://prove2.me/theorems/daf01816-d93b-5f94-b9ed-d4c38576e384
-- title:
--   The bulk contracts with an input that does not cross 2^63 — NoSignedWrap, the kernel, armv8, update and one-shot contracts with it, and ProvOk over them
-- statement:
--   `NoSignedWrap a n` says that the `n` bytes at address `a` do not cross $2^{63}$ when `a` is read as a signed 64-bit integer: $\mathrm{toInt}(a) + n \le 2^{63}$, where $\mathrm{toInt}(a)$ is $a$ if $a < 2^{63}$ and $a - 2^{64}$ otherwise. A buffer lying wholly below $2^{63}$, wholly at or above it, or running past $2^{64}$ back to address 0 satisfies it; a buffer containing the addresses $2^{63} - 1$ and $2^{63}$ does not. Four contracts of the bundle `AesGcmDebian_Spec` get it as one more precondition, on their input pointer and input length, with their postconditions, ghost values and stack frames unchanged: `kernelSpecNoWrap kl enc` is `kernelSpec kl enc` with `NoSignedWrap` on `in` (`x0`) and $|x|$; `armv8GcmSpecNoWrap enc pl` is `armv8GcmSpec enc pl` with it on `in` (`x0`) and $|x|$; `provUpdateSpecNoWrap PRep pl` is `provUpdateSpec PRep pl` with it on `in` (`x1`) and `len`; `provOneShotSpecNoWrap PRep pl` is `provOneShotSpec PRep pl` with it on `in` (`x3`) and `in_len`. `ProvOkNoWrap PRep` is `ProvOkNonNull PRep` (bundle `AesGcmDebian_InitkeyNonNull`) with `provUpdateSpecNoWrap` and `provOneShotSpecNoWrap` in place of `provUpdateSpec` and `provOneShotSpec`: `armv8_aes_gcm_initkey` (`internalOk`, `provInitkeyNonNullSpec`), `ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update` (`internalOk`), `ossl_gcm_cipher_final` and `ossl_gcm_one_shot` meet their contracts over `PRep`.
--
--   **Why.** The contracts of `AesGcmDebian_Spec` bound no data address, and the loops of the six `unroll8_eor3` kernels compare pointers as signed numbers. In `aes-gcm-armv8-unroll8_64.pl`, the encrypting AES-128 kernel sets, at lines 280–285 and 428, “`mov $main_end_input_ptr, $byte_length`”, “`sub $main_end_input_ptr, $main_end_input_ptr, #1 @ byte_len - 1`”, “`and $main_end_input_ptr, $main_end_input_ptr, #0xffffffffffffff80 @ number of bytes to be processed in main loop (at least 1 byte must be handled by tail)`”, “`add $main_end_input_ptr, $main_end_input_ptr, $input_ptr`”, and tests, at lines 436–437, “`cmp $input_ptr, $main_end_input_ptr @ check if we have <= 8 blocks`”, “`b.ge .L128_enc_tail @ handle tail`”, and at lines 722 and 760, “`cmp $input_ptr, $main_end_input_ptr @ LOOP CONTROL`”, “`b.lt .L128_enc_main_loop`”; the other five kernels have the same code. `b.ge` and `b.lt` are signed comparisons. When the input crosses $2^{63}$, `main_end_input_ptr` is negative as a signed number while `input_ptr` is not, the main loop is skipped and the tail, which handles at most eight blocks, runs at once; the kernel still returns the full byte count. Run on the semantics, every one of the six kernels on 32 blocks starting 256 bytes below $2^{63}$ computes only the first 8 output blocks correctly. On the same 32 blocks ending exactly at $2^{63}$, lying above $2^{63}$, or wrapping past $2^{64}$, it computes them all. The update and the one-shot reach the kernels from 512 bytes on (`AES_GCM_ENC_BYTES`), so their contracts need the condition too. The precondition is not in the source. AArch64 Linux user addresses are below $2^{48}$ (or $2^{52}$), and a top-byte pointer tag is the same throughout one buffer, so no real buffer crosses $2^{63}$; the model's flat 64-bit address space is what allows one.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/aes-gcm-armv8-unroll8_64.pl lines 280–285, 428, 436–437, 722 and 760 (the pointer compares of unroll8_eor3_aes_gcm_enc_128_kernel; the other five kernels have the same code)

import Definitions.hex_ed.hex_32.Def_AesGcmDebian_InitkeyNonNull

/-!
# The bulk contracts with an input that does not cross address `2^63`

The contracts of bundle `AesGcmDebian_Spec` bound no data address. The loops of the six
`unroll8_eor3_aes_gcm_{enc,dec}_{128,192,256}_kernel` routines of `aes-gcm-armv8-unroll8_64.pl` compare
the input pointer with `main_end_input_ptr = input_ptr + ((byte_len - 1) & ~127)` by signed branches
(`cmp`, then `b.ge` or `b.lt`). The contracts here add to the precondition that the input buffer, its
start read as a signed 64-bit integer, does not run past `2^63`: `NoSignedWrap`. They are
`kernelSpec`, `armv8GcmSpec`, `provUpdateSpec` and `provOneShotSpec` with that condition on the input
pointer, and `ProvOkNoWrap` is `ProvOkNonNull` with the last two in place of theirs.
-/

namespace AesGcmDebian

open Arm64 Arm64.Obj

/-- The `n` bytes at `a` do not cross `2^63` when `a` is read as a signed integer:
`a.toInt + n ≤ 2^63`. -/
def NoSignedWrap (a : BitVec 64) (n : Nat) : Prop :=
  a.toInt + (n : Int) ≤ 2 ^ 63

/-- `kernelSpec kl enc` with the input (`x0`, `|x|` bytes) satisfying `NoSignedWrap`; the
postcondition is unchanged. -/
def kernelSpecNoWrap (kl : Nat) (enc : Bool) : Spec BulkGhost :=
  { kernelSpec kl enc with
    pre := fun g s0 =>
      ⌜NoSignedWrap (s0.readReg64 .x0) g.input.length⌝ ∗ (kernelSpec kl enc).pre g s0 }

/-- `armv8GcmSpec enc pl` with the input (`x0`, `|x|` bytes) satisfying `NoSignedWrap`; the
postcondition is unchanged. -/
def armv8GcmSpecNoWrap (enc : Bool) (pl : Placement) : Spec (BulkGhost × BitVec 32) :=
  { armv8GcmSpec enc pl with
    pre := fun gc s0 =>
      ⌜NoSignedWrap (s0.readReg64 .x0) gc.1.input.length⌝ ∗ (armv8GcmSpec enc pl).pre gc s0 }

/-- `provUpdateSpec PRep pl` with the input (`x1`, the `len` bytes `x`) satisfying `NoSignedWrap`;
the postcondition is unchanged. -/
def provUpdateSpecNoWrap (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × Option Bool × List (BitVec 8) × List (BitVec 8) × BitVec 32) :=
  { provUpdateSpec PRep pl with
    pre := fun g s0 =>
      match g with
      | (_, _, _, _, _, _, x, _, _) =>
        ⌜NoSignedWrap (s0.readReg64 .x1) x.length⌝ ∗ (provUpdateSpec PRep pl).pre g s0 }

/-- `provOneShotSpec PRep pl` with the input (`x3`, the `in_len` bytes `x`) satisfying
`NoSignedWrap`; the postcondition is unchanged. -/
def provOneShotSpecNoWrap (PRep : ProvRep) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Bool × List (BitVec 8) × Option Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      BitVec 32) :=
  { provOneShotSpec PRep pl with
    pre := fun g s0 =>
      match g with
      | (_, _, _, _, _, _, _, _, x, _, _, _) =>
        ⌜NoSignedWrap (s0.readReg64 .x3) x.length⌝ ∗ (provOneShotSpec PRep pl).pre g s0 }

/-- `ProvOkNonNull PRep` with `provUpdateSpecNoWrap` and `provOneShotSpecNoWrap` in place of
`provUpdateSpec` and `provOneShotSpec`: `armv8_aes_gcm_initkey`, `ossl_gcm_setiv`,
`ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final` and
`ossl_gcm_one_shot` meet their contracts. -/
def ProvOkNoWrap (PRep : ProvRep) : Prop :=
  internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" (provInitkeyNonNullSpec PRep) ∧
  publicOk "ossl_gcm_setiv" (provSetivSpec PRep) ∧
  publicOk "ossl_gcm_aad_update" (provAadSpec PRep) ∧
  internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
    (provUpdateSpecNoWrap PRep) ∧
  publicOk "ossl_gcm_cipher_final" (provFinalSpec PRep) ∧
  publicOk "ossl_gcm_one_shot" (provOneShotSpecNoWrap PRep)

end AesGcmDebian


