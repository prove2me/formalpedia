-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.mulCommRealFactors
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:49:06.973752+00:00
-- url     : https://prove2.me/submissions/667372b7-8c2c-4509-b17c-db55088fefe0

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a * b = b * a :=
  mul_comm a b
