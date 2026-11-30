-- Prove2me | solution 1 for relu_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:21:18.348818+00:00
-- url     : https://prove2.me/submissions/e1b44742-cbb9-4419-85c9-5f397846148c

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution : (relu 0 = 0) := by
  have : max (0 : Real) (0 : Real) = (0 : Real) := by exact max_self 0
  dsimp [relu]
  simp only [max_self, NNReal.mk_zero]
