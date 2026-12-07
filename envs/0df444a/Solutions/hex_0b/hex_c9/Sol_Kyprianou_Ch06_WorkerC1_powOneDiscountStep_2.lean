-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.powOneDiscountStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.198493+00:00
-- url     : https://prove2.me/submissions/8ad6a2db-338b-494c-98b4-772c71fd5e02

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 1 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
