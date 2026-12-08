-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailShiftLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.853371+00:00
-- url     : https://prove2.me/submissions/714c45cd-e02c-4142-80db-c838e7bfd6bc

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a s : NNReal) : a - s ≤ a := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
