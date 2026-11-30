-- Prove2me | solution 1 for Gleason.inner_lift_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:24:34.82573+00:00
-- url     : https://prove2.me/submissions/f750c8c2-f8eb-41d1-b21b-18ba3ef5b103

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_67.hex_36.Thm_Gleason_norm_add_pos
public import Theorems.hex_1f.hex_ce.Thm_Gleason_inner_lift

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : 0 < ⟪p, lift p v⟫_ℝ := by
  rw [inner_lift hp hv]; exact inv_pos.mpr (norm_add_pos hp hv)
end Gleason
