-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftLeReflV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:47.221715+00:00
-- url     : https://prove2.me/submissions/f323d3a3-9e46-4a56-88a4-277bfe87a062

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : s ≤ s := by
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
