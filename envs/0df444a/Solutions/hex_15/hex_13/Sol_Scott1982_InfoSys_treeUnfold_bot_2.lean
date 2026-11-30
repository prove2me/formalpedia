-- Prove2me | solution 2 for Scott1982.InfoSys.treeUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:02:02.216971+00:00
-- url     : https://prove2.me/submissions/451ddcc0-491a-4369-a9f1-aca4a2e4de87

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_1a.hex_f0.Def_Scott1982_Factoid81
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem solution : treeUnfold A treeBot = SumToken.bot := rfl
