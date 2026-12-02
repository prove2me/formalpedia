-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumRangeSuccCommV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:42:49.48192+00:00
-- url     : https://prove2.me/submissions/be96878a-6ee9-42b5-b7f2-eee00a7bef54

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 1), f i = ∑ i ∈ Finset.range n, f i + f n := by
  exact Finset.sum_range_succ f n
