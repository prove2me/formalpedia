-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addCommRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:45:14.898874+00:00
-- url     : https://prove2.me/submissions/979269d1-af5a-48b0-8d30-8347a4e0f021

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : a + b = b + a := by
  exact add_comm a b
