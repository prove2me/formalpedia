-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_pieceDens_pos_8ed22d5a6611
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:56.01769+00:00
-- url     : https://prove2.me/submissions/6ff36716-1cd0-4bb2-acee-ab084db2ca6f

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_a7.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_det_jacC_trans_ne_zero_012057f1c6a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) (j i : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hi : 0 < ψ.χ i ((A.chart j).symm y)) :
    0 < pieceDens A ψ j i y := by
  have hyo : y ∈ overlap A j i :=
    ⟨hy, ψ.tsupport_subset i (subset_tsupport _ (Function.mem_support.mpr hi.ne'))⟩
  rw [pieceDens, indicator_of_mem hyo]
  exact mul_pos hi (Complex.normSq_pos.mpr (det_jacC_trans_ne_zero A j i hyo))
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
