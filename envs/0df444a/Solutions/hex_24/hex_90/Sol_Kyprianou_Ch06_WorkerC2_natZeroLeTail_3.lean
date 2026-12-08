-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.natZeroLeTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:01.876568+00:00
-- url     : https://prove2.me/submissions/52fefd3f-7948-42f8-a3f8-9d617099f29a

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : 0 ≤ n := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
