-- Prove2me | solution 1 for Comp.HideOrRun.lStepF_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:47:37.353892+00:00
-- url     : https://prove2.me/submissions/08e1c30b-1983-4870-8346-7b9c647f24d4

import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_b8.hex_95.Def_Comp_QualitativeAlmostFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
import Definitions.hex_6b.hex_4f.Def_Comp_HideOrRunQ
import Theorems.hex_3f.hex_41.Thm_Comp_HideOrRun_aF_eq_aC
import Theorems.hex_4e.hex_8e.Thm_Comp_HideOrRun_bF_eq_bC

set_option autoImplicit true
set_option linter.hashCommand false
open Comp
open Csg
open Comp.HideOrRun
namespace Comp.HideOrRun
theorem _root_.solution (x y : Finset HR) (s : HR) : game.lStepF x y s = lStepC x y s := by
  funext w
  unfold CsgQ.lStepF lStepC
  rw [bF_eq_bC, aF_eq_aC]
end Comp.HideOrRun
