-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.oneMulRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:13.5161+00:00
-- url     : https://prove2.me/submissions/e948b613-a0cd-4374-9a55-5db05934fffd

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 1 * a = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
