-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.NNRealLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.22829+00:00
-- url     : https://prove2.me/submissions/e16797f7-a4fc-4a99-87d7-4c3eb74c8400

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
