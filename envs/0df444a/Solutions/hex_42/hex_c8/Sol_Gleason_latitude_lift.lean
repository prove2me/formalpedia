-- Prove2me | solution 1 for Gleason.latitude_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:11:23.40547+00:00
-- url     : https://prove2.me/submissions/2685466d-2cba-4ab7-b70a-dcba2bfd90a2

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_92.hex_da.Thm_Gleason_norm_sq_add_of_inner_zero
public import Theorems.hex_1f.hex_ce.Thm_Gleason_inner_lift

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) :
    latitude p (lift p v) = 1 / (1 + ‖v‖ ^ 2) := by
  rw [latitude, inner_lift hp hv, inv_pow, ← norm_sq_add_of_inner_zero hp hv, one_div]
end Gleason
