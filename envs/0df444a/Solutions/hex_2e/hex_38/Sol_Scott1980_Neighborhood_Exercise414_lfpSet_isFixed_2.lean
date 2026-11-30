-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise414.lfpSet_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:15.079234+00:00
-- url     : https://prove2.me/submissions/c54c11f0-44d2-45e9-8534-0eb11884a4dc

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem solution (f : Set A → Set A) (hf : Monotone f) :
    f (lfpSet f) = lfpSet f := by
  have h1 : f (lfpSet f) ⊆ lfpSet f := by
    intro a ha x hx
    have hsub : lfpSet f ⊆ x := fun b hb => hb x hx
    exact hx (hf hsub ha)
  apply Set.Subset.antisymm h1
  intro a ha
  exact ha (f (lfpSet f)) (hf h1)

