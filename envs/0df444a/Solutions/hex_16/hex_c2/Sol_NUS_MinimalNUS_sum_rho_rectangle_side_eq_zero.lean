-- Prove2me | solution 1 for NUS.MinimalNUS.sum_rho_rectangle_side_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:30:11.95308+00:00
-- url     : https://prove2.me/submissions/311a58bc-fe16-44de-b736-b254a66e3c99

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_9b.hex_14.Thm_NUS_sum_isub_eq_zero
import Theorems.hex_71.hex_d3.Thm_NUS_MinimalNUS_rho_eq_isub_add_isub

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y)
    (t : ↑(rectangle X Y)) :
    (∑ k ∈ X, S.rho P t.1 k = 0) ∧ (∑ k ∈ Y, S.rho P t.1 k = 0) := by
  classical
  obtain ⟨i, hi, j, hj, ht⟩ := t.2
  obtain ⟨i', hi', j', hj', hEq⟩ := hinv s(i, j) ⟨i, hi, j, hj, rfl⟩
  rw [ht]
  rw [rho_eq_isub_add_isub S P hEq]
  have hji : j ∉ X := fun h => Finset.disjoint_left.mp hXY h hj
  have hj'i : j' ∉ X := fun h => Finset.disjoint_left.mp hXY h hj'
  have hij : i ∉ Y := fun h => Finset.disjoint_left.mp hXY hi h
  have hi'j : i' ∉ Y := fun h => Finset.disjoint_left.mp hXY hi' h
  constructor
  · rw [Finset.sum_add_distrib, sum_isub_eq_zero X hi hi']
    simp [isub, hji, hj'i]
  · rw [Finset.sum_add_distrib, sum_isub_eq_zero Y hj hj']
    simp [isub, hij, hi'j]
end NUS.MinimalNUS
