-- Prove2me | solution 2 for Scott1982.InfoSys.LamDCon_empty
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T14:58:02.768769+00:00
-- url     : https://prove2.me/submissions/04ead2ec-58c2-41f1-adf8-ceaabe436b96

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

theorem lamDForgetFinset_empty : lamDForgetFinset A (∅ : Finset (LamDToken A)) = ∅ :=
  rfl

theorem solution : LamDCon A (∅ : Finset (LamDToken A)) := by
  simpa [LamDCon, lamDForgetFinset_empty] using LamConDepth_empty A
