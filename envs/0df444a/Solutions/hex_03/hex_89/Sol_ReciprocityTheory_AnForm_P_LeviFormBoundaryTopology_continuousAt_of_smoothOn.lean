-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.continuousAt_of_smoothOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:51.060986+00:00
-- url     : https://prove2.me/submissions/33814b24-563a-4222-828b-cba8846f1ac9

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Theorems.hex_e8.hex_cf.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {U : Set X} (hU : IsOpen U) {g : X → ℝ} (hg : A.SmoothOn U g) {y : X} (hy : y ∈ U) :
    ContinuousAt g y := by
  obtain ⟨j, hj⟩ := A.cover y
  apply continuousAt_of_chart A g y j hj
  have hmem : (A.chart j) y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U := by
    refine ⟨(A.chart j).map_source hj, ?_⟩
    show (A.chart j).symm ((A.chart j) y) ∈ U
    rw [(A.chart j).left_inv hj]
    exact hy
  exact (hg j).continuousOn.continuousAt (((A.chart j).isOpen_inter_preimage_symm hU).mem_nhds hmem)
end ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
