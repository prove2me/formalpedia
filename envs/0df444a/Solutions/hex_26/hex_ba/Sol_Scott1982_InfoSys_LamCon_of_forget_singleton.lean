-- Prove2me | solution 1 for Scott1982.InfoSys.LamCon_of_forget_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:19:28.37064+00:00
-- url     : https://prove2.me/submissions/35b44671-c95d-4bd0-a290-1df666d94e88

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_0d.hex_f7.Thm_Scott1982_InfoSys_LamCon_singleton_bot
import Theorems.hex_4d.hex_38.Thm_Scott1982_InfoSys_LamCon_singleton_atom
import Theorems.hex_00.hex_6e.Thm_Scott1982_InfoSys_lamForgetFinset_singleton
import Theorems.hex_6f.hex_3d.Thm_Scott1982_InfoSys_LamCon_singleton_funTok

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (p : LamToken A) :
    LamCon A (lamForgetFinset A {p}) := by
  rw [lamForgetFinset_singleton]
  match p with
  | ⟨.bot, _⟩ => exact LamCon_singleton_bot A
  | ⟨.atom x, _⟩ => exact LamCon_singleton_atom A x
  | ⟨.funTok u v, hWF⟩ => exact LamCon_singleton_funTok A u v hWF.1 hWF.2
end Scott1982.InfoSys
