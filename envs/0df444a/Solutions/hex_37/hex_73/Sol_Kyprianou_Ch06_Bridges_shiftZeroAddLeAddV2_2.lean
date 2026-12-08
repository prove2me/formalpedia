-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftZeroAddLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.317199+00:00
-- url     : https://prove2.me/submissions/8eb2ab40-4cf8-49a5-9d31-0948d0e7e328

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : 0 + s ≤ t + s := by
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
