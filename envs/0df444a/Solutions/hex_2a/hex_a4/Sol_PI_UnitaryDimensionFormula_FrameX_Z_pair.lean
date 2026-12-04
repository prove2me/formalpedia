-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.Z_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:36:47.554698+00:00
-- url     : https://prove2.me/submissions/ddcabb7e-15c9-4852-9fec-5896c15ab78a

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_09.hex_9d.Thm_PI_UnitaryDimensionFormula_FrameX_sub_hA_left
import Theorems.hex_77.hex_c6.Thm_P2M_PI_UnitaryDimensionFormula_FrameX_Z_hA_mL__c48b5d770cd6
import Theorems.hex_6c.hex_04.Thm_PI_UnitaryDimensionFormula_NormCutK_Z_hA_mL
import Theorems.hex_54.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_sub_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {X}
variable (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word)
include hJ hE
omit hJ hE
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution {x x' y y' : VA X.B.I} (hx : x - x' ∈ mL X.B.I X.B.g) (hy : y - y' ∈ mL X.B.I X.B.g)
    (hyL : y ∈ X.B.I.Lf) (hx'L : x' ∈ X.B.I.Lf) :
    ZMod' X.B.I X.B.g (hA X.B.I x y - hA X.B.I x' y') := by
  have e1 : hA X.B.I x y - hA X.B.I x' y' = hA X.B.I (x - x') y + hA X.B.I x' (y - y') := by
    rw [hA_sub_right, sub_hA_left x x' y]; ring
  rw [e1]
  exact Z_add X.B.I X.B.g (Z_hA_mL X hx hyL) (Z_hA_mL' hy hx'L)
end PI.UnitaryDimensionFormula.FrameX
