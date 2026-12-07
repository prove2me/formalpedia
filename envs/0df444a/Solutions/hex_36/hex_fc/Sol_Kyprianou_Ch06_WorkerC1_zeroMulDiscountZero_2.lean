-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.zeroMulDiscountZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:15.819051+00:00
-- url     : https://prove2.me/submissions/8c436ea9-4f72-4b0e-8b59-7f5799b74928

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 0 * a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
