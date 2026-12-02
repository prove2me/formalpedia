-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailSubRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:37:43.58018+00:00
-- url     : https://prove2.me/submissions/482cb03b-5b59-4782-ac79-50343219146c

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (a : NNReal × E) (h : s ≤ a.1) : (a.1 - s) + s = a.1 := by
  exact tsub_add_cancel_of_le h
