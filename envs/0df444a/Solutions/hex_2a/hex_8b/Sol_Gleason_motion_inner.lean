-- Prove2me | solution 1 for Gleason.motion_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:10:42.689068+00:00
-- url     : https://prove2.me/submissions/07393115-573b-414c-af0a-460eef38dfeb

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (p e₀ e₁ q x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪motion p e₀ e₁ q x, motion p e₀ e₁ q y⟫_ℝ = ⟪x, y⟫_ℝ := by
  unfold motion
  split_ifs with h
  · exact (Classical.choose_spec (exists_motion h.1 h.2.1 h.2.2.1 h.2.2.2)).1 x y
  · rfl
end Gleason
