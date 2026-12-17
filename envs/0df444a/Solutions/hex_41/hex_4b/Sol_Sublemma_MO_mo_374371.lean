-- Prove2me | solution 1 for Sublemma.MO.mo_374371
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:30:50.083579+00:00
-- url     : https://prove2.me/submissions/79732ac2-477b-4cd3-9e7d-a2eae2378457

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Real.Basic
import Mathlib

set_option autoImplicit false

theorem solution : ∀ (n : ℕ) (x : Fin n → ℝ),
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ (Finset.univ.val.map x).esymm j) ↔ ∀ i, 0 ≤ x i := by
  intro n x
  constructor
  · intro h i
    by_contra hi
    simp only [not_le] at hi
    set s : Multiset ℝ := Finset.univ.val.map x with hs
    have hcard : Multiset.card s = n := by simp [hs]
    have hmem : x i ∈ s := by simp [hs]
    have key := Multiset.prod_X_add_C_eq_sum_esymm s
    have := congrArg (Polynomial.eval (-x i)) key
    have hL : Polynomial.eval (-x i) (s.map (fun r => Polynomial.X + Polynomial.C r)).prod = 0 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      exact ⟨x i, hmem, by simp⟩
    rw [hL] at this
    rw [Polynomial.eval_finset_sum] at this
    have hpos : 0 < -x i := by linarith
    have hsum : 0 < ∑ j ∈ Finset.range (Multiset.card s + 1),
        Polynomial.eval (-x i) (Polynomial.C (s.esymm j) * Polynomial.X ^ (Multiset.card s - j)) := by
      rw [← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (Multiset.card s + 1) by simp)]
      have h0 : 0 < Polynomial.eval (-x i) (Polynomial.C (s.esymm 0) * Polynomial.X ^ (Multiset.card s - 0)) := by
        simp [Multiset.esymm]
        positivity
      refine add_pos_of_pos_of_nonneg h0 (Finset.sum_nonneg ?_)
      intro j hj
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hj' : 1 ≤ j ∧ j ≤ n := by
        simp [Finset.mem_erase, Finset.mem_range] at hj
        omega
      have := h j hj'.1 hj'.2
      positivity
    linarith
  · intro h j _ _
    unfold Multiset.esymm
    apply Multiset.sum_nonneg
    intro a ha
    simp only [Multiset.mem_map] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    apply Multiset.prod_nonneg
    intro r hr
    have hr' : r ∈ (Finset.univ.val.map x) := Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hr
    simp only [Multiset.mem_map] at hr'
    obtain ⟨i, _, rfl⟩ := hr'
    exact h i
