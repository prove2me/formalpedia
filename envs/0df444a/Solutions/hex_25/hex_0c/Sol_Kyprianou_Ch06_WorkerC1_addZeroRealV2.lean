-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addZeroRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:03:11.898864+00:00
-- url     : https://prove2.me/submissions/2b8b806b-32cc-4065-ac58-709ba163c6a7

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a + 0 = a := by
  exact add_zero a
