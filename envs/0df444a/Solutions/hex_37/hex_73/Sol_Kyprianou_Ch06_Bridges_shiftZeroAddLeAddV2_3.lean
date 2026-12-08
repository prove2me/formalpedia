-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftZeroAddLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.784763+00:00
-- url     : https://prove2.me/submissions/46a16379-4484-42fd-9b37-0f316dbef42b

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
