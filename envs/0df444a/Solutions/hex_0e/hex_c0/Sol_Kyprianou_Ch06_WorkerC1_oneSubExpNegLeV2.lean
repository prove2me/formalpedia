-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.oneSubExpNegLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:37:08.322755+00:00
-- url     : https://prove2.me/submissions/ae787c5f-222b-4605-915f-6b758f36783d

import Mathlib
set_option autoImplicit false
theorem solution
    (t : Real) (ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith
