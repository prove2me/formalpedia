-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise515.park_least
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:21:03.524052+00:00
-- url     : https://prove2.me/submissions/5ee0962c-3c7e-45b3-98f0-636173593fe0

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Pointwise Scott1980.Neighborhood.Exercise515

theorem aux_arden {S : Type*} [Monoid S] (z v w : Set S) (hzw : z * w ⊆ w) (hv : v ⊆ w) : star z * v ⊆ w := by
  have key : ∀ n, kpow z n * v ⊆ w := by
    intro n
    induction n with
    | zero => simpa [kpow] using hv
    | succ n ih =>
      show z * kpow z n * v ⊆ w
      rw [mul_assoc]
      exact (Set.mul_subset_mul_left ih).trans hzw
  rintro s ⟨a, ⟨n, ha⟩, b, hb, rfl⟩
  exact key n (Set.mul_mem_mul ha hb)
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
theorem _root_.solution (a b c d : Set S) {x y : Set S}
    (hx : x = a * x ∪ b * y ∪ c) (hy : y = b * x ∪ a * y ∪ d) :
    parkX a b c d ⊆ x ∧ parkY a b c d ⊆ y  := by
  have hy' : star a * (b * x ∪ d) ⊆ y := by
    refine aux_arden a _ y ?_ ?_
    · intro s hs
      rw [hy]; exact Or.inl (Or.inr hs)
    · rintro s (h | h)
      · rw [hy]; exact Or.inl (Or.inl h)
      · rw [hy]; exact Or.inr h
  have hxx : parkX a b c d ⊆ x := by
    refine aux_arden (parkA a b) (parkC a b c d) x ?_ ?_
    · unfold parkA
      rw [Set.union_mul]
      rintro s (h | h)
      · rw [hx]; exact Or.inl (Or.inl h)
      · have : s ∈ b * (star a * (b * x)) := by
          simpa only [mul_assoc] using h
        have h2 : s ∈ b * y :=
          Set.mul_subset_mul_left (fun t ht => hy' (Set.mul_subset_mul_left Set.subset_union_left ht)) this
        rw [hx]; exact Or.inl (Or.inr h2)
    · unfold parkC
      rintro s (h | h)
      · rw [hx]; exact Or.inr h
      · have : s ∈ b * (star a * d) := by simpa only [mul_assoc] using h
        have h2 : s ∈ b * y :=
          Set.mul_subset_mul_left (fun t ht => hy' (Set.mul_subset_mul_left Set.subset_union_right ht)) this
        rw [hx]; exact Or.inl (Or.inr h2)
  refine ⟨hxx, ?_⟩
  unfold parkY
  refine fun s hs => hy' ?_
  exact Set.mul_subset_mul_left (Set.union_subset_union_left d (Set.mul_subset_mul_left hxx)) hs

