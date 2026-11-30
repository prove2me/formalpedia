-- Prove2me | solution 1 for GlobalTheory.T.iteratedFDeriv_weighted_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:28:56.481205+00:00
-- url     : https://prove2.me/submissions/5c5ebb05-007d-4748-a051-fbdb7e6ab44e

import Mathlib
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegral
import Mathlib
import Definitions.hex_c9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegralStatement
import Theorems.hex_64.hex_d3.Thm_GlobalTheory_iteratedFDeriv_integral_smul_schwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type} [MeasurableSpace W] (μ : Measure W) (Φ : W → SchwartzMap V ℂ) (φ : W → ℂ),
    (∀ n : ℕ, ∃ B : W → ℝ, Integrable B μ ∧ ∀ w x, ‖φ w‖ * ‖iteratedFDeriv ℝ n (Φ w) x‖ ≤ B w) →
    (∀ (n : ℕ) (x : V), AEStronglyMeasurable (fun w => φ w • iteratedFDeriv ℝ n (Φ w) x) μ) →
    ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n (fun y => ∫ w, φ w * Φ w y ∂μ) x = ∫ w, φ w • iteratedFDeriv ℝ n (Φ w) x ∂μ := by
  first | exact @GlobalTheory.iteratedFDeriv_integral_smul_schwartz | exact GlobalTheory.iteratedFDeriv_integral_smul_schwartz | (intros; apply GlobalTheory.iteratedFDeriv_integral_smul_schwartz <;> assumption)
end _root_.GlobalTheory.T
