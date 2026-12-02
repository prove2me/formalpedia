-- Prove2me | Definitions.hex_2e.hex_79.Def_BsD003
-- name    : BsD003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T09:12:46.590017+00:00
-- url     : https://prove2.me/theorems/2e7982d1-505c-52b7-a12b-2a221bd1802a
-- title:
--   Definitions bundle BsD003
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 1 declaration of that development: 1 definition. The definitions and types are `AesGcmDebianAll.Bs.checkAj`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Bsaes.MathA`.
--
--   **Imports.** It imports the published bundle `Def_AesGcmDebian_Spec`; the bundle `BsD000` of this split.
--
--   **Imported by** (directly, in this split): the statements `AesGcmDebianAll.Bs.checkA_6_bs` and `AesGcmDebianAll.Bs.checkA_7_bs`; the proofs of `AesGcmDebianAll.Bs.checkA_6_bs`, `AesGcmDebianAll.Bs.checkA_7_bs` and `AesGcmDebianAll.Bs.checkA_ok_bs`.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathA
/-! # `layerA_pf`: round-0 key, `TBL` with M0SR, bit-slice -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-- One plane of `checkA` (the whole check at once exceeds the verifier's memory). -/
def checkAj (j : Nat) : Bool :=
  (List.range 128).all fun i => decide (gt (symRun segA initA) j i = some (EA j i))

end AesGcmDebianAll.Bs
end


