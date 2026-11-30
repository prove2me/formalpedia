-- Prove2me | solution 1 for LefebvreVariations.squarefree_parity_eq_mertens
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T23:45:25.883614+00:00
-- url     : https://prove2.me/submissions/a980e6f6-29e6-4787-bf99-80e682799e3f

import Mathlib

open ArithmeticFunction in
lemma moebius_eq_parity (n : ℕ) :
    (moebius n : ℝ) = (if Squarefree n ∧ Even n.primeFactors.card then 1 else 0) -
      (if Squarefree n ∧ Odd n.primeFactors.card then 1 else 0) := by
  by_cases hs : Squarefree n
  · have h0 : n ≠ 0 := hs.ne_zero
    have hω : n.primeFactors.card = cardFactors n := by
      rw [← (cardDistinctFactors_eq_cardFactors_iff_squarefree h0).2 hs,
        cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]
    rw [moebius_apply_of_squarefree hs, ← hω]
    rcases Nat.even_or_odd n.primeFactors.card with he | ho
    · simp [hs, he, he.neg_one_pow, Nat.not_odd_iff_even.2 he]
    · simp [hs, ho, ho.neg_one_pow, Nat.not_even_iff_odd.2 ho]
  · simp [hs, moebius_eq_zero_of_not_squarefree hs]

theorem solution (N : ℕ) :
    let pos (N : ℕ) := (Finset.Icc 1 N).filter fun n => Squarefree n ∧ Even n.primeFactors.card
    let neg (N : ℕ) := (Finset.Icc 1 N).filter fun n => Squarefree n ∧ Odd n.primeFactors.card
    ((pos N).card : ℝ) - ((neg N).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) := by
  intro pos neg
  rw [Finset.sum_congr rfl fun n _ => moebius_eq_parity n, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole]
