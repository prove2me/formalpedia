-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddAssocV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:32.895535+00:00
-- url     : https://prove2.me/submissions/d6022293-c3a0-42c7-9dc4-dfc68f21d4a7

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b c : NNReal) : (a + b) + c = a + (b + c) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
