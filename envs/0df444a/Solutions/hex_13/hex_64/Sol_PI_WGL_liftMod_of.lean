-- Prove2me | solution 1 for PI.WGL.liftMod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:14.037735+00:00
-- url     : https://prove2.me/submissions/6c4b8d35-f193-4c62-844e-f8e9d012af8f

import Definitions.hex_0c.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftEqvDiv
import Definitions.hex_70.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftEqvWt
import Definitions.hex_a8.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftDecomp
import Definitions.hex_15.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_NablaSqLeOfGen
import Definitions.hex_18.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftFock
import Definitions.hex_91.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTuple
import Definitions.hex_88.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftAsm
import Definitions.hex_54.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ConstructionLift
import Theorems.hex_a6.hex_8f.Thm_PI_WGL_decomp_of
import Theorems.hex_ed.hex_89.Thm_PI_WGL_equivariant_divisibility
import Theorems.hex_0c.hex_99.Thm_PI_WGL_equivariant_last_degree
import Theorems.hex_46.hex_4f.Thm_PI_WGL_equivariant_partial_weight
import Theorems.hex_56.hex_d3.Thm_PI_WGL_fockDetect_of
import Theorems.hex_8a.hex_aa.Thm_PI_WGL_liftMod_asm
import Theorems.hex_09.hex_5e.Thm_PI_WGL_tuple_decomposition_formula
import Theorems.hex_8d.hex_fd.Thm_PI_WGL_zComm_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions MvPolynomial
namespace PI.WGL
theorem _root_.solution (h3 : PI.HwIrred) (h4 : PI.GTBranch) (hZ : CapelliZ) (hV : ZScalarVanish)
    (hN : Numbers) (hX : XiFacts) : LiftMod :=
  liftMod_asm hZ hV hN hX equivariant_divisibility equivariant_partial_weight (decomp_of h4 equivariant_last_degree)
    (zComm_of h4 equivariant_divisibility equivariant_partial_weight) (fockDetect_of h3 equivariant_divisibility) tuple_decomposition_formula
end PI.WGL
