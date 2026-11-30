-- Prove2me | solution 1 for Scott1982.InfoSys.treeUnfold_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:47.919582+00:00
-- url     : https://prove2.me/submissions/b7a8032a-393f-4c38-b28a-54be8aeeadaa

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
namespace Scott1982.InfoSys
theorem _root_.solution : treeUnfold A treeBot = SumToken.bot := rfl
end Scott1982.InfoSys
