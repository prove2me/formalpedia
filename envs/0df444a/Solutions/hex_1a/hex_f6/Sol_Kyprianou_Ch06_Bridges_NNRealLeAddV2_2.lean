-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.NNRealLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:23.846483+00:00
-- url     : https://prove2.me/submissions/716d4f7c-12e4-473e-9f09-90e12ff71edf

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a b : NNReal) : a <= a + b := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
