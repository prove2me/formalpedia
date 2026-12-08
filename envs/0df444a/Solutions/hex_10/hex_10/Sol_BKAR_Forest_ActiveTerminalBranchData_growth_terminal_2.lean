-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.growth_terminal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:53:33.636485+00:00
-- url     : https://prove2.me/submissions/79f8af19-7806-47fb-9ebe-696fe2a04aff

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution (data : ActiveTerminalBranchData F)
    (e : {e // e ∈ F.activeEdges}) :
    (data.growth e).terminal = (data.tail e).terminal := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
