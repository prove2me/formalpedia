-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.powOneDiscountStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:11:27.488295+00:00
-- url     : https://prove2.me/submissions/24a9b984-c75e-4695-9d41-d01a37804676

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 1 = a :=
  pow_one a
