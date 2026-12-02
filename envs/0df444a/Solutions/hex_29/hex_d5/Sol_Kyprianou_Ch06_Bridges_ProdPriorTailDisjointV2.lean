-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:19:11.988995+00:00
-- url     : https://prove2.me/submissions/56725c7c-a90b-42a1-bbc3-05a3edc2a611

import Mathlib
set_option autoImplicit false
theorem solution (E : Type) (s : NNReal) :
    Disjoint {a : NNReal × E | a.1 ≤ s} {a : NNReal × E | s < a.1} := by
  apply Set.disjoint_left.mpr
  intro x hx1 hx2
  have h1p : x.1 ≤ s := hx1
  have h2p : s < x.1 := hx2
  exact (not_lt_of_ge h1p) h2p
