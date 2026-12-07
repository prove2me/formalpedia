-- Prove2me | Definitions.hex_f2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfNormalisedSteps
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfNormalisedSteps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:39:44.671219+00:00
-- url     : https://prove2.me/theorems/f2042bd0-1fbd-511c-86cc-33902ae38343
-- title:
--   Equal Word Generic Bound Of Normalised Steps
-- statement:
--   Definitions and structural lemmas for Equal Word Generic Bound Of Normalised Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EqualWordGenericBoundOfNormalisedSteps.lean

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqualWordGenericBoundOfCutBoundPositiveStatement
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericHeightBoundOfLocalEstimatesStatement
import Definitions.hex_11.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticGenericBoundOfChoiceStepPositiveStatement
import Definitions.hex_38.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnalyticConstantGenericBoundOfNormalisedStepsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_sizes_of_hypotheses
import Theorems.hex_c3.hex_35.Thm_Formalism_L2_SG_Pf_MainEqCut_meanAmplitudeGeneric_holds
import Theorems.hex_f5.hex_fa.Thm_Formalism_L2_SG_Pf_MainEqSteps_stepHeightG_of_normOne
import Theorems.hex_da.hex_02.Thm_GlobalTheory_T_analyticConstantGenericBound_of_normalisedSteps
import Theorems.hex_60.hex_3d.Thm_GlobalTheory_T_analyticGenericBound_of_choiceStep_positive
import Theorems.hex_0f.hex_5c.Thm_GlobalTheory_T_equalWordGenericBound_of_cutBound_positive
import Theorems.hex_5b.hex_fa.Thm_GlobalTheory_T_generic_height_bound_of_local_estimates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos
namespace GlobalTheory.SnPos
theorem rowMainEqP_of_pinned (hCh : PN.NGChain) (hC : StepClassG) (hN : StepNormalsG) (hP : StepPointsG)
    (hO : StepNormOneG) (hTi : TieOfCtx) (hB : StepChoiceConstantsC) (hE : StepPinExists) (hV : StepTermVanishG)
    (hL : StepLocGenPinnedG) (hT : StepThmBGP) : GlobalTheory.SnPos.RowMainEqP :=
  GlobalTheory.T.equalWordGenericBound_of_cutBound_positive hCh Formalism.L2.SG.Pf.MainEqCut.meanAmplitudeGeneric_holds
    (GlobalTheory.T.generic_height_bound_of_local_estimates Formalism.L2.SG.NGCut.sizes_of_hypotheses hC hN hP (stepHeightG_of_normOne hO)
      (GlobalTheory.T.analyticGenericBound_of_choiceStep_positive hTi hB (GlobalTheory.T.analyticConstantGenericBound_of_normalisedSteps hE hV hL hT)))
example : PN.NGChain → StepClassG → StepNormalsG → StepPointsG → StepNormOneG → TieOfCtx → StepChoiceConstantsC →
    StepPinExists → StepTermVanishG → StepLocGenPinnedG → StepThmBGP → GlobalTheory.SnPos.RowMainEqP :=
  rowMainEqP_of_pinned
end GlobalTheory.SnPos


