-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markPartialSumNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:24:06.572442+00:00
-- url     : https://prove2.me/submissions/1ee84d3a-b745-4e71-80a2-059a2bab2e3a

import Mathlib
set_option autoImplicit false
theorem solution (M : Nat → Real) (n : Nat)
    (hM : ∀ i, i < n → 0 ≤ M i) :
    0 ≤ ∑ i ∈ Finset.range n, M i := by
  apply Finset.sum_nonneg
  intro i hi
  exact hM i (Finset.mem_range.mp hi)
