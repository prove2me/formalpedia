-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailInterCountableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:47:34.024328+00:00
-- url     : https://prove2.me/submissions/39b73965-4664-47ef-b8e4-d8de2dc60b62

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    (A ∩ {a | s < a.1}).Countable := by
  exact hA.mono Set.inter_subset_left
