-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:26:03.336798+00:00
-- url     : https://prove2.me/submissions/e9a022dd-9abe-4a69-824b-450227029a91

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_ab.hex_78.Thm_GlobalTheory_LocalDivisor_ord_pow
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_FixNormCls_ord_inv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) (n : ℤ) :
    ord P (x ^ n) = n * ord P x := by
  cases n with
  | ofNat n => simp only [Int.ofNat_eq_coe, zpow_natCast]; exact ord_pow P hx n
  | negSucc n => rw [zpow_negSucc, ord_inv, ord_pow P hx, Int.negSucc_eq]; push_cast; ring
end GlobalTheory.LocalDivisor
