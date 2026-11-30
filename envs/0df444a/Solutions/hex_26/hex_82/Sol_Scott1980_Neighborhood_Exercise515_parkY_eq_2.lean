-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise515.parkY_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:42:36.677274+00:00
-- url     : https://prove2.me/submissions/e0b099d7-38a8-46ee-bfa2-b5f8e9eda7e7

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_06.hex_9c.Thm_Scott1980_Neighborhood_Exercise515_kpow_zero
import Theorems.hex_91.hex_e8.Thm_Scott1980_Neighborhood_Exercise515_kpow_succ
import Theorems.hex_d5.hex_79.Thm_Scott1980_Neighborhood_Exercise515_star_mul_isFixed
attribute [local simp] Scott1980.Neighborhood.Exercise515.kpow_zero
attribute [local simp] Scott1980.Neighborhood.Exercise515.kpow_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (a b c d : Set S) :
    parkY a b c d = b * parkX a b c d ∪ a * parkY a b c d ∪ d := by
  have hfix : a * parkY a b c d ∪ (b * parkX a b c d ∪ d) = parkY a b c d :=
    star_mul_isFixed a (b * parkX a b c d ∪ d)
  conv_lhs => rw [← hfix]
  simp only [Set.union_assoc, Set.union_comm]
end Scott1980.Neighborhood.Exercise515
