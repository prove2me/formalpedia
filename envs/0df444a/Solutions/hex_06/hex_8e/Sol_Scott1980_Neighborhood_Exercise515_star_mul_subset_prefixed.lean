-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise515.star_mul_subset_prefixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:34:07.765957+00:00
-- url     : https://prove2.me/submissions/badb9e68-a5e0-49eb-8e3e-aee8947090c4

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Theorems.hex_1c.hex_d8.Thm_Scott1980_Neighborhood_Exercise515_smul_assoc
import Theorems.hex_06.hex_9c.Thm_Scott1980_Neighborhood_Exercise515_kpow_zero
import Theorems.hex_91.hex_e8.Thm_Scott1980_Neighborhood_Exercise515_kpow_succ
import Theorems.hex_49.hex_9a.Thm_Scott1980_Neighborhood_Exercise515_mem_star
attribute [local simp] Scott1980.Neighborhood.Exercise515.kpow_zero
attribute [local simp] Scott1980.Neighborhood.Exercise515.kpow_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise515
theorem _root_.solution (z v x : Set S) (hx : z * x ∪ v ⊆ x) : star z * v ⊆ x := by
  have hvx : v ⊆ x := Set.subset_union_right.trans hx
  have hzx : z * x ⊆ x := Set.subset_union_left.trans hx
  have hpow : ∀ n, kpow z n * v ⊆ x := by
    intro n
    induction n with
    | zero => rw [kpow_zero, one_mul]; exact hvx
    | succ m ih =>
        rw [kpow_succ, smul_assoc]
        exact (Set.mul_subset_mul_left ih).trans hzx
  intro s hs
  rw [Set.mem_mul] at hs
  obtain ⟨a, ha, t, ht, rfl⟩ := hs
  obtain ⟨n, hn⟩ := mem_star.mp ha
  exact hpow n (by rw [Set.mem_mul]; exact ⟨a, hn, t, ht, rfl⟩)
end Scott1980.Neighborhood.Exercise515
