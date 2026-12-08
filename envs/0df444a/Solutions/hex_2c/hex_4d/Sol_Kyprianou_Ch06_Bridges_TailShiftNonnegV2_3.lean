-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailShiftNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:05.81188+00:00
-- url     : https://prove2.me/submissions/c62c4bc6-9ad1-4956-ac74-a192937eab17

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a s : NNReal) : 0 ≤ a - s := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
