-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ofRealNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:23.661547+00:00
-- url     : https://prove2.me/submissions/e29cc093-109c-44ed-bccd-c6e8165790ad

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false
theorem solution (x : Real) : ENNReal.ofReal x ≠ ⊤ := by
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
