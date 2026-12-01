-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.zeroMulDiscountZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:21:51.981029+00:00
-- url     : https://prove2.me/submissions/73488e4e-fbc1-4783-9634-d08e741ac7b9

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 0 * a = 0 :=
  zero_mul a
