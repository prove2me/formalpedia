-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailCoeNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:57:44.961473+00:00
-- url     : https://prove2.me/submissions/789af65f-b272-4620-ae95-210d088878c0

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by
  exact WithTop.coe_ne_top
