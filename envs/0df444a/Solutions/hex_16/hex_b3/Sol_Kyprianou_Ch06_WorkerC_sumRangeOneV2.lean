-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.sumRangeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:52:36.995255+00:00
-- url     : https://prove2.me/submissions/b22bfff4-3738-4dfb-8792-5b23cb1f744b

import Mathlib
set_option autoImplicit false
theorem solution
    (f : Nat → Real) : ∑ i ∈ Finset.range (0 + 1), f i = f 0 := by
  simp
