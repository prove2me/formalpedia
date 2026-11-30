-- Prove2me | solution 1 for GlobalTheory.FoldLe.tsum_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:58:16.073799+00:00
-- url     : https://prove2.me/submissions/e0483ed3-5557-4de2-b0f8-87c5e973e821

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe
namespace GlobalTheory.FoldLe
theorem _root_.solution {α ι : Type} [MeasurableSpace α] (μ : Measure α) (f : ι → α → ℝ≥0∞) :
    ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (add_le_add le_rfl ih).trans (le_lintegral_add (f a) (fun x => ∑ i ∈ s, f i x))
    _ ≤ ∫⁻ x, ∑' i, f i x ∂μ := lintegral_mono fun x => ENNReal.sum_le_tsum _
end GlobalTheory.FoldLe
