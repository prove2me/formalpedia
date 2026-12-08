-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.shiftLeReflV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:06.918104+00:00
-- url     : https://prove2.me/submissions/45f16634-33f5-45c0-8791-11f569d9f4ed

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
