-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.leTransChain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:52.892868+00:00
-- url     : https://prove2.me/submissions/93216a7f-0367-4711-a3f3-c83ad00714b5

import Mathlib
set_option autoImplicit false
theorem solution (a b c : Real) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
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
