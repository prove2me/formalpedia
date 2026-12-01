-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeLeCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:24:57.629566+00:00
-- url     : https://prove2.me/submissions/839f7bd9-4979-4599-8807-0e16329f0a71

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a ≤ b) : (a : WithTop NNReal) ≤ (b : WithTop NNReal) := by
  exact_mod_cast h
