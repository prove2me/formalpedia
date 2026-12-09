-- Prove2me | solution 1 for GlobalTheory.T.change_of_variables_injective_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:39.454893+00:00
-- url     : https://prove2.me/submissions/f701954c-9767-4278-9181-a22475e73abd

import Mathlib
import Definitions.hex_8c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfVariablesInjectiveIndicator
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_c2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfVariablesInjectiveIndicatorStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_integral_comp_mul_eq_integral_mul_indicator_jacobian
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (g h : (Fin d → ℂ) → Fin d → ℂ) (g' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s : Set (Fin d → ℂ)) (F φ K : (Fin d → ℂ) → ℝ), MeasurableSet s → (∀ x ∈ s, HasFDerivWithinAt g (g' x) s x) → Set.InjOn g s → (∀ x ∈ s, h (g x) = x) → (∀ x ∈ s, (g' x).det ≠ 0) → (∀ x, x ∉ s → F x = 0) → K = (g '' s).indicator (fun w => F (h w) * |(g' (h w)).det|⁻¹) → ∫ x, φ (g x) * F x = ∫ w, φ w * K w := by
  first | exact @GlobalTheory.integral_comp_mul_eq_integral_mul_indicator_jacobian | exact GlobalTheory.integral_comp_mul_eq_integral_mul_indicator_jacobian | (intros; apply GlobalTheory.integral_comp_mul_eq_integral_mul_indicator_jacobian <;> assumption)
end _root_.GlobalTheory.T
