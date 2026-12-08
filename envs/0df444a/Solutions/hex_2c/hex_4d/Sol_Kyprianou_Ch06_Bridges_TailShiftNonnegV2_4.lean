-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.TailShiftNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.342362+00:00
-- url     : https://prove2.me/submissions/1e33d253-0bdb-4640-95d2-fabfcbc197fd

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
