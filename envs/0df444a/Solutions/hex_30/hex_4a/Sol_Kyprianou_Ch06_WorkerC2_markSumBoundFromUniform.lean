-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markSumBoundFromUniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:16:52.212826+00:00
-- url     : https://prove2.me/submissions/ca443b25-f824-440b-9627-edcd0dcf3066

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) (K : Real) (n : Nat)
    (hM : ∀ i, i < n → M i ≤ K) :
    ∑ i ∈ Finset.range n, M i ≤ n * K := by
  have h : ∑ i ∈ Finset.range n, M i ≤ ∑ _i ∈ Finset.range n, K :=
    Finset.sum_le_sum (fun i hi => hM i (Finset.mem_range.mp hi))
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
