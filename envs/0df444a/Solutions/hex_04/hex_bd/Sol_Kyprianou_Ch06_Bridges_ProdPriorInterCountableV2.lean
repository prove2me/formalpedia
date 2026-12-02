-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorInterCountableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:49:26.288881+00:00
-- url     : https://prove2.me/submissions/b502eb10-ea1c-4c92-8579-fc6a6e8a6774

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    (A ∩ {a : NNReal × E | a.1 ≤ s}).Countable := by
  exact hA.mono Set.inter_subset_left
