-- Prove2me | solution 1 for Gleason.norm_motion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:10.780576+00:00
-- url     : https://prove2.me/submissions/a6ee2d26-c148-41d0-b12d-c46a9e87f5fc

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_2a.hex_8b.Thm_Gleason_motion_inner

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) : ‖motion p e₀ e₁ q x‖ = 1 := by
  refine norm_eq_one_of_real_inner_self ?_
  rw [motion_inner, real_inner_self_eq_norm_sq, hx]; norm_num
end Gleason
