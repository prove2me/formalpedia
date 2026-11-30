-- Prove2me | solution 1 for GlobalTheory.T.integral_double_series_interchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:37.48708+00:00
-- url     : https://prove2.me/submissions/4dcbcd81-8785-40f6-9e8c-466a0dadd2e4

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDoubleSeriesInterchange
import Mathlib
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDoubleSeriesInterchangeStatement
import Theorems.hex_bc.hex_3d.Thm_GlobalTheory_integral_tsum_prod_of_bounded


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
theorem _root_.solution : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (𝓕 : Set X), μ 𝓕 ≠ ⊤ → ∀ (ι κ : Type) [Countable ι] [Countable κ]
    (Φ : ι → κ → X → ℂ), (∀ i k, Measurable (Φ i k)) → ∀ C : ℝ,
    (∀ u, Summable (fun p : ι × κ => ‖Φ p.1 p.2 u‖) ∧ ∑' p : ι × κ, ‖Φ p.1 p.2 u‖ ≤ C) →
    (∫ u in 𝓕, ∑' p : ι × κ, Φ p.1 p.2 u ∂μ = ∑' i, ∫ u in 𝓕, ∑' k, Φ i k u ∂μ) ∧
      Summable (fun i => ‖∫ u in 𝓕, ∑' k, Φ i k u ∂μ‖) := by
  first | exact @GlobalTheory.integral_tsum_prod_of_bounded | exact GlobalTheory.integral_tsum_prod_of_bounded | (intros; apply GlobalTheory.integral_tsum_prod_of_bounded <;> assumption)
end _root_.GlobalTheory.T
