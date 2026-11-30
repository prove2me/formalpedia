-- Prove2me | solution 1 for SoberonConvexBody.Cells.measurable_signCharacter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:00.097739+00:00
-- url     : https://prove2.me/submissions/2d72ab52-32cd-4d06-b7f4-aa742cb40ccb

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Theorems.hex_60.hex_27.Thm_SoberonConvexBody_Cells_signCharacter_eq_prod

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.Cells
namespace SoberonConvexBody.Cells
theorem _root_.solution (c : HyperplaneCfg) (I : Walsh4.Index) :
    Measurable (signCharacter c I) := by
  have heq : signCharacter c I = fun x =>
      ∏ i ∈ I, if c.offset i <= inner Real x (c.normal i)
        then (1 : Real) else -1 := funext (signCharacter_eq_prod c I)
  rw [heq]
  apply Finset.measurable_prod
  intro i _
  apply Measurable.ite
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurable_const
  · exact measurable_const
end SoberonConvexBody.Cells
