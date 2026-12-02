-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T15:06:22.365424+00:00
-- url     : https://prove2.me/submissions/f4b9612e-6140-49a5-8fd3-211da55c25a2

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a b : NNReal) : a ≤ b + a := by
  simp
