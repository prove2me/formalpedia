-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:40.643794+00:00
-- url     : https://prove2.me/submissions/5eccc13a-9185-48c2-9c34-f13bd5058556

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open scoped NNReal ENNReal
theorem solution (x : Real) : 0 ≤ ENNReal.ofReal (Real.exp x) := by 
  first | exact le_rfl | exact bot_le | exact le_top
