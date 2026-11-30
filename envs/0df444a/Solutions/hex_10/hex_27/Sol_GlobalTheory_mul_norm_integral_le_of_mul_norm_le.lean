-- Prove2me | solution 1 for GlobalTheory.mul_norm_integral_le_of_mul_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:47.880596+00:00
-- url     : https://prove2.me/submissions/d3eb3e00-5a16-4c61-8b1b-068a61687f08

import Mathlib
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {α E : Type} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) (f : α → E) (B : α → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hB : Integrable B μ) (h : ∀ k, c * ‖f k‖ ≤ B k) :
    c * ‖∫ k, f k ∂μ‖ ≤ ∫ k, B k ∂μ := by
  calc c * ‖∫ k, f k ∂μ‖ = ‖∫ k, c • f k ∂μ‖ := by
        rw [integral_smul, norm_smul, Real.norm_of_nonneg hc]
    _ ≤ ∫ k, B k ∂μ := norm_integral_le_of_norm_le hB
        (Filter.Eventually.of_forall fun k => by rw [norm_smul, Real.norm_of_nonneg hc]; exact h k)
end GlobalTheory
