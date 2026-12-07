-- Prove2me | solution 3 for Scott1982.InfoSys.treeUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:02:10.666896+00:00
-- url     : https://prove2.me/submissions/f2f297d3-22fe-4391-818f-049bcdcacf0f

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
theorem solution : treeUnfold A treeBot = SumToken.bot := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
