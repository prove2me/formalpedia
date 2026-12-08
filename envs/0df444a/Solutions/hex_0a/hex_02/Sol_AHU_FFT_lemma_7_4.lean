-- Prove2me | solution 1 for AHU.FFT.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:08:38.834692+00:00
-- url     : https://prove2.me/submissions/b44492c5-3212-48fe-9486-19031b466f53

import Mathlib

namespace AHUFFTLemma74Aux

theorem main {S : Type*} [CommRing S] (k : ℕ) (a : S) :
    ∑ i ∈ Finset.range (2 ^ k), a ^ i = ∏ i ∈ Finset.range k, (1 + a ^ (2 ^ i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, pow_succ, mul_two, Finset.sum_range_add, mul_add, mul_one,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_add, add_comm]

end AHUFFTLemma74Aux

theorem solution {S : Type*} [CommRing S] (k : ℕ) (hk : 1 ≤ k) (a : S) :
    ∑ i ∈ Finset.range (2 ^ k), a ^ i = ∏ i ∈ Finset.range k, (1 + a ^ (2 ^ i)) :=
  AHUFFTLemma74Aux.main k a
