-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.onePowDiscountBase
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:14:20.563888+00:00
-- url     : https://prove2.me/submissions/fc752f69-559a-4e72-9069-9738ae691596

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : (1 : Real) ^ n = 1 :=
  one_pow n
