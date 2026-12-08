-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailCoeNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:43:53.245787+00:00
-- url     : https://prove2.me/submissions/dd237303-204b-49d7-8590-cab0744d8052

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by 
  first | rfl | trivial | tauto
