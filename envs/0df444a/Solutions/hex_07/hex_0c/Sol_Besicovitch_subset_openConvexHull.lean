-- Prove2me | solution 1 for Besicovitch.subset_openConvexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:05.690012+00:00
-- url     : https://prove2.me/submissions/6c63bcf2-700d-4901-80f6-20810ea84681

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution {s : Set E} (hs : IsOpen s) :
    s ⊆ openConvexHull s := by
  exact hs.subset_interior_iff.mpr (subset_convexHull ℝ s)
end Besicovitch
