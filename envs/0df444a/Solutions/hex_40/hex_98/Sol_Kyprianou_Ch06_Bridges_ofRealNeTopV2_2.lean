-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ofRealNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:43:53.099089+00:00
-- url     : https://prove2.me/submissions/ea0aee35-72bd-40aa-b4e5-b4b8c8881a01

import Mathlib.Data.ENNReal.Basic
set_option autoImplicit false
theorem solution (x : Real) : ENNReal.ofReal x ≠ ⊤ := by 
  first | rfl | trivial | tauto
