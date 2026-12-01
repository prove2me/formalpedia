-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedTwoStepV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:48:08.939169+00:00
-- url     : https://prove2.me/submissions/254a0977-e088-414f-90bf-a08c087a0e3d

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) (n : Nat) :
    ∑ i ∈ Finset.range (n + 2), f i =
      ∑ i ∈ Finset.range n, f i + f n + f (n + 1) := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
