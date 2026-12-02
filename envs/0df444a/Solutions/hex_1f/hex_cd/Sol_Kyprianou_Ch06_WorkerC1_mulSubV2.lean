-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.mulSubV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:07:34.259076+00:00
-- url     : https://prove2.me/submissions/8099991b-fc46-4cce-93d3-9fb22d7ee160

import Mathlib
set_option autoImplicit false
theorem solution
    (a b c : Real) : (a - b) * c = a * c - b * c := by
  rw [sub_mul]
