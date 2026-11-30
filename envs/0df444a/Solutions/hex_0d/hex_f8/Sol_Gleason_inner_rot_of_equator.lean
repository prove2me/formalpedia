-- Prove2me | solution 1 for Gleason.inner_rot_of_equator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:54:06.03581+00:00
-- url     : https://prove2.me/submissions/d143cebc-91a5-4271-a17b-eafcd5ae9989

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
include hp
omit hp
namespace Gleason
theorem _root_.solution {e : EuclideanSpace ℝ (Fin 3)} (he : e ∈ equator p) :
    ⟪e, rot p e⟫_ℝ = 0 := by
  rw [rot, he.2, zero_smul, zero_add]
  exact inner_cross_right p e
end Gleason
