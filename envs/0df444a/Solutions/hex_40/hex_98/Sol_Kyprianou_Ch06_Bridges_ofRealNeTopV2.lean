-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:29:32.359427+00:00
-- url     : https://prove2.me/submissions/0af45704-2048-486d-a7ce-ff0e44802b01

import Mathlib
set_option autoImplicit false
theorem solution (x : Real) : ENNReal.ofReal x ≠ ⊤ := by
  exact ENNReal.ofReal_ne_top
