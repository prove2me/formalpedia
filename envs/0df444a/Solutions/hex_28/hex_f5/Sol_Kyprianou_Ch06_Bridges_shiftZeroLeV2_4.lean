-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.shiftZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.372927+00:00
-- url     : https://prove2.me/submissions/195eb964-4307-4595-aa6b-4c280164da2e

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : 0 ≤ a := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
