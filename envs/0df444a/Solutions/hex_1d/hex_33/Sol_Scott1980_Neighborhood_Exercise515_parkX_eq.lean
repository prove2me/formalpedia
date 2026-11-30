-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.parkX_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:42:26.539503+00:00
-- url     : https://prove2.me/submissions/a2be3458-91eb-4429-8913-82d6526fa69a

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_1c.hex_d8.Thm_Scott1980_Neighborhood_Exercise515_smul_assoc
import Theorems.hex_cf.hex_83.Thm_Scott1980_Neighborhood_Exercise515_sunion_mul
import Theorems.hex_13.hex_11.Thm_Scott1980_Neighborhood_Exercise515_smul_union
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
    parkX a b c d = a * parkX a b c d ∪ b * parkY a b c d ∪ c := by
  have hfix : parkA a b * parkX a b c d ∪ parkC a b c d = parkX a b c d :=
    star_mul_isFixed (parkA a b) (parkC a b c d)
  conv_lhs => rw [← hfix]
  simp only [parkA, parkC, parkY, sunion_mul, smul_union, smul_assoc,
    Set.union_comm, Set.union_left_comm]
end Scott1980.Neighborhood.Exercise515
