-- Prove2me | solution 1 for Gleason.lift_mem_northern
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:30:51.641357+00:00
-- url     : https://prove2.me/submissions/3e1e78d4-8820-4722-86b4-8d5eced2fe62

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_1e.hex_6d.Thm_Gleason_norm_lift
public import Theorems.hex_2e.hex_59.Thm_Gleason_inner_lift_pos

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) : lift p v ∈ northern p :=
  ⟨norm_lift hp hv, (inner_lift_pos hp hv).le⟩
end Gleason
