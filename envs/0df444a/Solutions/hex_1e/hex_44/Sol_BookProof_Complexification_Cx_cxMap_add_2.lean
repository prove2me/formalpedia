-- Prove2me | solution 2 for BookProof.Complexification.Cx.cxMap_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:33:18.679233+00:00
-- url     : https://prove2.me/submissions/ffdaf3d4-ad67-4b3c-91da-9daad1686604

-- Generated from Complexification.lean — theorem BookProof.Complexification.Cx.cxMap_add
import Mathlib
import Definitions.hex_99.hex_bf.Def_Complexification
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData
open BookProof.Complexification
open BookProof.Complexification.Cx


open scoped RealInnerProductSpace
open RCLike


set_option linter.unusedSectionVars false

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem solution (m n : W →L[ℝ] W) : cxMap (m + n) = cxMap m + cxMap n := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
