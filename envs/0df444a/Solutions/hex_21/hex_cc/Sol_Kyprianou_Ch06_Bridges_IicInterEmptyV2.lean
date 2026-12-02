-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.IicInterEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:07:53.438779+00:00
-- url     : https://prove2.me/submissions/035fe7a7-b41a-430e-90d0-162a960fdf75

import Mathlib
set_option autoImplicit false
theorem solution (s : NNReal) :
    {a : NNReal | a ≤ s} ∩ {a : NNReal | s < a} = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨h1, h2⟩ := h
  have h1p : x ≤ s := h1
  have h2p : s < x := h2
  exact (not_lt_of_ge h1p) h2p
