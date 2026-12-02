-- Prove2me | solution 1 for Besicovitch.subset_diameterThickening_of_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:33.444337+00:00
-- url     : https://prove2.me/submissions/dbf20753-5c45-42a4-93cf-db6456153da3

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution
    {u s : Set X} {p : ℝ}
    (hu : IsBounded u) (hus : (u ∩ s).Nonempty)
    (hdiam : Metric.diam u < p * Metric.diam s) : u ⊆ diameterThickening p s := by
  obtain ⟨y, hyu, hys⟩ := hus
  intro x hxu
  rw [diameterThickening, Metric.mem_thickening_iff]
  exact ⟨y, hys, (Metric.dist_le_diam_of_mem hu hxu hyu).trans_lt hdiam⟩
end Besicovitch
