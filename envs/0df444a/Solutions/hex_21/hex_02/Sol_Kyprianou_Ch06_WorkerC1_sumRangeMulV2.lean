-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.sumRangeMulV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:00:35.537681+00:00
-- url     : https://prove2.me/submissions/4b9b9014-4ad1-4d51-a75a-c1e9d76252df

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (c : Real) (n : Nat) : c * ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, c * f i := by
  rw [Finset.mul_sum]
