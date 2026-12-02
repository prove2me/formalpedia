-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:01:29.946987+00:00
-- url     : https://prove2.me/submissions/3746d441-9c73-4d4e-bcbc-5282119eca36

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a b : NNReal) : a ≤ a + b := by
  have h0 : (0 : NNReal) ≤ b := bot_le
  have h := add_le_add_left h0 a
  simpa using h
