-- Prove2me | solution 1 for Gleason.le_symmetrise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:06.883904+00:00
-- url     : https://prove2.me/submissions/1da7df5d-6d3d-4800-aeb3-d7dd1a763b6a

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ g u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : 2 * m ≤ symmetrise p g s := by
  have := hm s hs
  have := hm _ (norm_rot hp hs)
  rw [symmetrise]; linarith
end Gleason
