-- Prove2me | solution 1 for Besicovitch.convexAttachment_subset_diameterThickening_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:55.293925+00:00
-- url     : https://prove2.me/submissions/b3027e7c-c798-436e-9f5b-fec0c6b60c11

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.TotallyBounded
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution {F V : Set E}
    (hV_convex : Convex ℝ V) (hdiam : 0 < Metric.diam V) :
    convexAttachment F V ⊆ diameterThickening 3 V := by
  rw [convexAttachment, diameterThickening]
  calc
    closure (convexHull ℝ (F ∩ diameterThickening 2 V)) ⊆
        closure (diameterThickening 2 V) := by
      apply closure_mono
      apply convexHull_min inter_subset_right
      exact hV_convex.thickening _
    _ ⊆ Metric.cthickening (2 * Metric.diam V) V := by
      exact Metric.closure_thickening_subset_cthickening _ _
    _ ⊆ Metric.thickening (3 * Metric.diam V) V := by
      apply Metric.cthickening_subset_thickening'
      · positivity
      · nlinarith
end Besicovitch
