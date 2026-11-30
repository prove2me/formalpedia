-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_h_648a407c6327
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:08.459909+00:00
-- url     : https://prove2.me/submissions/cce0162c-6240-4c94-b685-8f75de2e0c40

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Theorems.hex_2b.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRep_h_a567715cdacf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData BoundedPshData)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {P : Ideal (MRing ι)} (A : HermLine ι) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) :
    (smoothRepConj P A).h z = A.h z := by
  classical
  unfold smoothRepConj
  split_ifs with h
  · exact h.choose_spec.2.2.2 z hz
  · exact smoothRep_h A hz
end GroundTheory.Heights₂.Heights.LowerBoundFree
