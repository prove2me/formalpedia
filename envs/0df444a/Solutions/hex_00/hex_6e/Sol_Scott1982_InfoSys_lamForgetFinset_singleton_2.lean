-- Prove2me | solution 2 for Scott1982.InfoSys.lamForgetFinset_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:02:11.553349+00:00
-- url     : https://prove2.me/submissions/434b4784-11ff-49aa-9901-da86f9d805d6

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
theorem solution (p : LamToken A) :
    lamForgetFinset A {p} = {p.val} := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
