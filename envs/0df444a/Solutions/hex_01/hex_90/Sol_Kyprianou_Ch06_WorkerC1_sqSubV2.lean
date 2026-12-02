-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.sqSubV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:05:01.250149+00:00
-- url     : https://prove2.me/submissions/47d96898-0e6b-47eb-bced-7b4477502134

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
  ring
