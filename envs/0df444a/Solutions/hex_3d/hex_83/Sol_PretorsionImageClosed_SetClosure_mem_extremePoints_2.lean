-- Prove2me | solution 2 for PretorsionImageClosed.SetClosure.mem_extremePoints
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:16.565934+00:00
-- url     : https://prove2.me/submissions/9f810692-2576-4612-884b-38ae43ff9613

module
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Closure
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_22.hex_cd.Def_PretorsionImageClosed_ConvexGeometry_Basic
set_option autoImplicit true
@[expose] public section
public section
open Set
open PretorsionImageClosed
open PretorsionImageClosed.SetClosure
variable {E : Type*} (c : SetClosure E)
variable {c}
theorem solution {C : Set E} {x : E} :
    x ∈ c.extremePoints C ↔ x ∈ C ∧ x ∉ c (C \ {x}) := by 
  exact Iff.rfl
