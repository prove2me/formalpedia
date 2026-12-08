-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CapelliTrace.coeff_prod_lin
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:50:41.878625+00:00
-- url     : https://prove2.me/submissions/5103b32f-72c6-4539-8aa4-b420b12b4e7f

import Mathlib.Algebra.Polynomial.Monic

set_option autoImplicit false

open Polynomial

theorem solution {A : Type} [Ring A] (l : List A) (k : ℕ)
    (hk : k + 1 = l.length) :
    ((l.map fun b => (X + C b : A[X])).prod).coeff k = l.sum := by
  nontriviality A
  have hall : ∀ m : List A,
      (m.map fun b => (X + C b : A[X])).prod.Monic ∧
      (m.map fun b => (X + C b : A[X])).prod.natDegree = m.length ∧
      (m.map fun b => (X + C b : A[X])).prod.nextCoeff = m.sum := by
    intro m
    induction m with
    | nil => simp [Polynomial.nextCoeff]
    | cons b m ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
      refine ⟨(monic_X_add_C b).mul ih.1, ?_, ?_⟩
      · rw [(monic_X_add_C b).natDegree_mul ih.1, natDegree_X_add_C, ih.2.1,
          Nat.add_comm]
      · rw [(monic_X_add_C b).nextCoeff_mul ih.1, nextCoeff_X_add_C, ih.2.2]
  have hs := (hall l).2.2
  simpa [Polynomial.nextCoeff, (hall l).2.1, ← hk] using hs
