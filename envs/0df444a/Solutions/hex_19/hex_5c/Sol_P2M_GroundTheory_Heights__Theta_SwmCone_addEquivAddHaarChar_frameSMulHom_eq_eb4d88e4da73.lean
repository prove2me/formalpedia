-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_addEquivAddHaarChar_frameSMulHom_eq_eb4d88e4da73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:05:58.243058+00:00
-- url     : https://prove2.me/submissions/077be9a0-4dc9-4617-9d7a-c92dcbd7f3d2

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_3e.hex_50.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_absF_pow_83680a10b3cd
import Theorems.hex_d4.hex_79.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_modE_eq_absF_797f75b808dc
import Theorems.hex_a9.hex_d8.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_det_frameSMulLin_2899b8f843ac
import Theorems.hex_a3.hex_ab.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_addEquivAddHaarChar_eq_absF_det_16728f0a45c5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (hR : ¬ DiscreteTopology R) (h : GL ι (R ⊗[K] E)) :
    addEquivAddHaarChar (frameSMulHom K E R ι n h) =
      modE R (Matrix.GeneralLinearGroup.det h) ^ n := by
  rw [WmSysEquiv.addEquivAddHaarChar_eq_absF_det hR (frameSMulLinEquiv K E R ι n h)
    (frameSMulHom K E R ι n h) (fun _ ↦ rfl)]
  rw [show ((frameSMulLinEquiv K E R ι n h : FrameSp K E R ι n ≃ₗ[R] FrameSp K E R ι n) :
      FrameSp K E R ι n →ₗ[R] FrameSp K E R ι n) =
      frameSMulLin K E R ι n (h : Matrix ι ι (R ⊗[K] E)) from rfl,
    det_frameSMulLin, absF_pow, modE_eq_absF]
  rfl
end GroundTheory.Heights₂.Theta.SwmCone
