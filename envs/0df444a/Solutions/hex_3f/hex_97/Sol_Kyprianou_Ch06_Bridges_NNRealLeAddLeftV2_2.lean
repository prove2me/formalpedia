-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.131928+00:00
-- url     : https://prove2.me/submissions/d79fed1e-431c-4cd4-81cd-2c8bf0f83937

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution (a b : NNReal) : a ≤ b + a := by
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
