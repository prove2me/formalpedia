-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.oneMulRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:55:13.232666+00:00
-- url     : https://prove2.me/submissions/ec529486-55fe-4c41-bf5b-86500ea8c9f9

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 1 * a = a := by
  exact one_mul a
