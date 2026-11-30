-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.bddPow_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:12:31.526187+00:00
-- url     : https://prove2.me/submissions/5ddc61db-8468-4940-b22a-dfc8314d6599

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_a1.hex_0e.Thm_GlobalTheory_JR_UnitChar_bddPow_of_eq
import Theorems.hex_50.hex_a6.Thm_GlobalTheory_UnitWitt_vecMulVec_self_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖) (w : Fin r → E) (a : E) (ha : a ≠ 0)
    (hN : star w ⬝ᵥ w = a + star a) : BddPow (refl w a ha hN) := by
  refine bddPow_of_eq _ (vecMulVec w (star w)) a⁻¹ (a + star a) ?_ ?_ rfl
  · rw [GlobalTheory.UnitWitt.vecMulVec_self_mul, hN]
  · have : 1 - a⁻¹ * (a + star a) = -(star a / a) := by field_simp; ring
    rw [this, norm_neg, norm_div, hstar, div_self (norm_ne_zero_iff.2 ha)]
end GlobalTheory.JR.UnitChar
