-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.onePowDiscountBase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:29.916857+00:00
-- url     : https://prove2.me/submissions/d970b1ad-5890-435c-89ad-890f0498a20c

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : (1 : Real) ^ n = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
