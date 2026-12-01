-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.mulNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:56:42.49429+00:00
-- url     : https://prove2.me/submissions/4021213f-7c3b-4422-97f5-e4e75bd5c797

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha hb
