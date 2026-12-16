-- Prove2me | solution 1 for P10AnfMinWeightTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T10:24:35.003558+00:00
-- url     : https://prove2.me/submissions/c6762475-a128-41d7-9f42-0000f25cae0e

import Definitions.hex_25.hex_54.Def_P10AnfMinWeight

@[expose] public section

open Finset P10AnfMinWeight

private theorem nonzero_contains_monomial {n : ℕ} (A : SparseBDD.Support n)
    (x : SparseBDD.X n) (h : anfEval A x ≠ 0) :
    ∃ T ∈ A, T ⊆ ones x := by
  by_contra hn
  push Not at hn
  apply h
  unfold anfEval
  apply Finset.sum_eq_zero
  intro T hT
  have hnot : ¬ T ⊆ ones x := fun hsub => hn T hT hsub
  obtain ⟨i, hiT, hiOnes⟩ := Finset.not_subset.mp hnot
  have hfalse : x i = false := by
    have hnot : x i ≠ true := by simpa [ones] using hiOnes
    cases hxi : x i <;> simp_all
  exact Finset.prod_eq_zero hiT (by simp [hfalse])

/-- The degree of a least ANF monomial is the minimum weight of any
nonzero input; its indicator is one such input. -/
theorem solution {n : ℕ} (A : SparseBDD.Support n) (hA : A.Nonempty) :
    ∃ S ∈ A,
      anfEval A (indicator S) ≠ 0 ∧ weight (indicator S) = S.card ∧
      (∀ T ∈ A, S.card ≤ T.card) ∧
      ∀ y : SparseBDD.X n, anfEval A y ≠ 0 → S.card ≤ weight y := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image A Finset.card hA
  refine ⟨S, hS, ?_, ?_, ?_, ?_⟩
  · rw [anfEval, Finset.sum_eq_single_of_mem S hS]
    · have hz : monomialEval (indicator S) S = 1 := by
        unfold monomialEval
        apply Finset.prod_eq_one
        intro i hi
        simp [indicator, hi]
      rw [hz]
      exact one_ne_zero
    · intro T hT hne
      have hnot : ¬ T ⊆ S := by
        intro hsub
        exact hne (Finset.eq_of_subset_of_card_le hsub (hmin T hT))
      obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hnot
      exact Finset.prod_eq_zero hiT (by simp [indicator, hiS])
  · simp [weight, ones, indicator]
  · exact hmin
  · intro y hy
    obtain ⟨T, hT, hsub⟩ := nonzero_contains_monomial A y hy
    exact (hmin T hT).trans (Finset.card_le_card hsub)

#print axioms solution
