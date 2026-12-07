-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.growthOrder_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:39:12.772563+00:00
-- url     : https://prove2.me/submissions/7379716e-7ce1-4468-a61d-e1cd209b3257

import Definitions.hex_5e.hex_83.Def_BKAR_CubePartition_Branches
import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution
    (data : ActiveTerminalBranchData (Forest.empty V))
    (e : {e // e ∈ (Forest.empty V).activeEdges}) :
    data.growthOrder e = e.val :: (data.tail e).order := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
