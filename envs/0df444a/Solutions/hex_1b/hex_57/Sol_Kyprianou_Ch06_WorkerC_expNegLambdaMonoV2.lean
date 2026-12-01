-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.expNegLambdaMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:58:32.256625+00:00
-- url     : https://prove2.me/submissions/22877c94-b13e-4d57-b7f5-91d58a918aa3

import Mathlib
set_option autoImplicit false
theorem solution
    (l s t : Real) (hl : 0 < l) (h : s ≤ t) :
    Real.exp (-l * t) ≤ Real.exp (-l * s) := by
  apply Real.exp_le_exp.mpr
  nlinarith
