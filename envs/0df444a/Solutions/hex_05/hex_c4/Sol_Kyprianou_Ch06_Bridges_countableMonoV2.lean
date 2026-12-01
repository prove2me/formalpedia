-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.countableMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:46:09.639164+00:00
-- url     : https://prove2.me/submissions/434eb7d3-23c6-47b6-8891-0109a4b2c37d

import Mathlib
set_option autoImplicit false

theorem solution {α : Type} (s t : Set α) (h : s.Countable) (hsub : t ⊆ s) : t.Countable := by
  exact h.mono hsub
