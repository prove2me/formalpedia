-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.mulNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:03.429209+00:00
-- url     : https://prove2.me/submissions/c3f37fbb-3070-4782-93d0-9725a2b869c8

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
