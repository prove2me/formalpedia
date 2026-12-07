-- Prove2me | solution 2 for N4Code.swap02_apply0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:10.459831+00:00
-- url     : https://prove2.me/submissions/5229e93b-761f-4920-8680-847659a3ffc2

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : swap02 0 = (2 : Fin 4) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
