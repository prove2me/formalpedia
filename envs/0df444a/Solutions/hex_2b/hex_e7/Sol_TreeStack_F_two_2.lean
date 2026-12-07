-- Prove2me | solution 2 for TreeStack.F_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:37.474775+00:00
-- url     : https://prove2.me/submissions/9f49dc4d-fdbe-4cd5-83cc-98ce985cad32

import Mathlib
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_de.hex_50.Def_TreeStack_Transfer
set_option autoImplicit false
open TreeStack
theorem solution : F 2 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
