-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_SwmCone_absF_pow_83680a10b3cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:39:50.21618+00:00
-- url     : https://prove2.me/submissions/167ca9a1-8ec1-4e1f-ba69-0509abd154f7

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
import Theorems.hex_bf.hex_ee.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_absF_mul_998a0816fc99
import Theorems.hex_3c.hex_d0.Thm_P2M_GroundTheory_Heights__Theta_SwmCone_absF_one_9124bdf6c6a5
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction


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
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
namespace GroundTheory.Heights₂.Theta.SwmCone
theorem _root_.solution (a : F) (k : ℕ) : IndefiniteRowSideFullHecke.WmSys.absF (a ^ k) = IndefiniteRowSideFullHecke.WmSys.absF a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, absF_one]
  | succ k ih => rw [pow_succ, pow_succ, absF_mul, ih]
end GroundTheory.Heights₂.Theta.SwmCone
