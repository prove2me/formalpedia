-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.norm_skMat_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:29.732663+00:00
-- url     : https://prove2.me/submissions/397215b9-e57f-455e-8635-31d46d177998

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Theorems.hex_ed.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_uToLieMat_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
theorem _root_.solution (x : UCo N) (r : ℝ) (hx : uToLie x ∈ Formalism.BasicNotions.ballU N 0 r) (a b : Fin N) :
    ‖skMat x a b‖ < r := by
  have hx' : ∑ i, ∑ j, ‖uToLieMat x i j‖ < r := hx
  rw [← uToLieMat_apply]
  calc ‖uToLieMat x ((eN N).symm a) ((eN N).symm b)‖
      ≤ ∑ j, ‖uToLieMat x ((eN N).symm a) j‖ :=
        Finset.single_le_sum (f := fun j => ‖uToLieMat x ((eN N).symm a) j‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ _)
    _ ≤ ∑ i, ∑ j, ‖uToLieMat x i j‖ :=
        Finset.single_le_sum (f := fun i => ∑ j, ‖uToLieMat x i j‖)
          (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ _)
    _ < r := hx'
end ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
