-- Prove2me | solution 1 for GlobalTheory.T.isSmoothEventuallyZeroCutoff_intervalIntegral_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:24.121142+00:00
-- url     : https://prove2.me/submissions/f277aca2-3d8b-4f5f-a3cc-737f5ef4de9e

import Mathlib
import Definitions.hex_24.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothEventuallyZeroCutoffIntervalIntegralDeri
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothEventuallyZeroCutoffIntervalIntegralDeriStatement
import Theorems.hex_38.hex_d6.Thm_GlobalTheory_PsCo_Pc1_isCutFn_intervalIntegral_and_deriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : ℝ → ℝ → ℝ) (a b : ℝ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) → (∃ R : ℝ, ∀ s ∈ Set.uIcc a b, ∀ y, R ≤ y → F s y = 0) → GlobalTheory.PsCo.Pc1.IsCutFn (fun y => ∫ s in a..b, F s y) ∧ ∀ y, deriv (fun y => ∫ s in a..b, F s y) y = ∫ s in a..b, deriv (F s) y := by
  first | exact @GlobalTheory.PsCo.Pc1.isCutFn_intervalIntegral_and_deriv | exact GlobalTheory.PsCo.Pc1.isCutFn_intervalIntegral_and_deriv | (intros; apply GlobalTheory.PsCo.Pc1.isCutFn_intervalIntegral_and_deriv <;> assumption)
end _root_.GlobalTheory.T
