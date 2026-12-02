-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftRestorePairV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:43:34.71158+00:00
-- url     : https://prove2.me/submissions/d129382d-75fb-4612-be9e-1940234cc2e8

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (a : NNReal × E) (h : s < a.1) :
    (((a.1 - s) + s, a.2) : NNReal × E) = a := by
  have hle : s ≤ a.1 := le_of_lt h
  have hrest : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le hle
  exact Prod.ext hrest rfl
