-- Prove2me | solution 3 for BKAR.Forest.ActiveTerminalBranchData.growth_terminal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:26.253581+00:00
-- url     : https://prove2.me/submissions/29179738-38f4-476a-938e-95aac7049f36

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold data.growth; try unfold terminal; try unfold data.tail; first | rfl | ring | abel | norm_num | simp_all | grind)
