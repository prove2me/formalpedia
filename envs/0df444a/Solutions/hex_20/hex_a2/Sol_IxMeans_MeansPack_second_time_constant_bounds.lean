-- Prove2me | solution 1 for IxMeans.MeansPack.second_time_constant_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:28:27.56356+00:00
-- url     : https://prove2.me/submissions/128a70a6-3714-45aa-b5a9-124ec6d3253d

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
namespace IxMeans.MeansPack
theorem _root_.solution : 0 ≤ P.CT2 ∧ 8 * P.CT2 ≤ P.indexMeanConstant := by
  have h2 := Real.log_two_gt_d9
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have ht : (9 / 2 : ℝ) ≤ Real.log 128 := by rw [h128]; linarith
  have hpi := Real.pi_le_four
  have hpi3 := Real.pi_gt_three
  have hl0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have habs : |P.fourthRootConstant + Real.log (2 * Real.pi)| ≤ |P.fourthRootConstant| + 7 := by
    have := abs_add_le P.fourthRootConstant (Real.log (2 * Real.pi))
    rw [abs_of_nonneg hl0] at this
    linarith
  have hA0 : 0 ≤ |P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2 := by positivity
  have hq0 : 0 ≤ (|P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2) / Real.log 128 := div_nonneg hA0 (by linarith)
  have hqm : (|P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2) / Real.log 128 * Real.log 128 =
      |P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2 := div_mul_cancel₀ _ (by linarith)
  have hq1 : 9 / 2 * ((|P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2) / Real.log 128) ≤
      |P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht hq0]
  have hr := abs_nonneg P.fourthRootConstant
  unfold CT2 indexMeanConstant
  constructor
  · linarith
  · linarith
end IxMeans.MeansPack
