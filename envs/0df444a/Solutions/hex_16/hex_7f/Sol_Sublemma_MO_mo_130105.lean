-- Prove2me | solution 1 for Sublemma.MO.mo_130105
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:33:21.299166+00:00
-- url     : https://prove2.me/submissions/c8147cd1-f135-48e6-b157-5b9a2dc24216

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

set_option autoImplicit false

theorem solution : ∀ (n : ℕ) (x y : Fin n → ℤ),
    (∃ j : Fin n, (x j = y j + 1 ∨ y j = x j + 1) ∧ ∀ i ≠ j, x i = y i) →
    (∑ i : Fin n, x i) % 2 ≠ (∑ i : Fin n, y i) % 2 := by
  intro n x y ⟨j, hj, heq⟩
  have hsum : (∑ i : Fin n, (x i - y i)) = x j - y j := by
    apply Finset.sum_eq_single j
    · intro i hi hij
      rw [heq i hij]
      simp
    · simp
  have hdiff : (∑ i : Fin n, x i) - (∑ i : Fin n, y i) = x j - y j := by
    rw [← Finset.sum_sub_distrib]
    exact hsum
  omega
