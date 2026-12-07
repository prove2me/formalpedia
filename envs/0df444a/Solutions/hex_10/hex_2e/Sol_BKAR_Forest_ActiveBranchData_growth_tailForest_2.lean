-- Prove2me | solution 2 for BKAR.Forest.ActiveBranchData.growth_tailForest
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:53.512253+00:00
-- url     : https://prove2.me/submissions/31967ceb-70c0-4ae4-ae68-a29f2ed8cd61

import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveBranchData
variable {F : Forest V}
theorem solution (data : ActiveBranchData F)
    (e : {e // e ∈ F.activeEdges}) :
    (data.growth e).tailForest = (data.extension e).forest := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
