-- Prove2me | solution 1 for Gleason.mem_descent_of_equator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:28:17.328943+00:00
-- url     : https://prove2.me/submissions/be9aeb7a-f212-477d-9b7e-d94a63bcd4be

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_ca.hex_8b.Thm_Gleason_equator_subset_northern

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution {p s t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ equator p)
    (hts : ⟪t, s⟫_ℝ = 0) : t ∈ descent p s := by
  refine ⟨equator_subset_northern p ht, ?_⟩
  rw [coldest, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_comm p t, ht.2,
    hts]
  ring
end Gleason
