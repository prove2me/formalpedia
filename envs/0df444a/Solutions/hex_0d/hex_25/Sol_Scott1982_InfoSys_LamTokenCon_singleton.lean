-- Prove2me | solution 1 for Scott1982.InfoSys.LamTokenCon_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:29.434699+00:00
-- url     : https://prove2.me/submissions/98632a54-5793-43bb-82ae-ba8bf55ff2d2

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_26.hex_ba.Thm_Scott1982_InfoSys_LamCon_of_forget_singleton

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (p : LamToken A) : LamTokenCon A {p} :=
  LamCon_of_forget_singleton A p
end Scott1982.InfoSys
