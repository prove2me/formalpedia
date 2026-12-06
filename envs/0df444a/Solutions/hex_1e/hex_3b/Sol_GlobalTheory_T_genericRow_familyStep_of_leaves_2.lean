-- Prove2me | solution 2 for GlobalTheory.T.genericRow_familyStep_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:50.085908+00:00
-- url     : https://prove2.me/submissions/1c179a2e-3f04-4fb2-87a7-ef48883811e2

import Mathlib
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericRowFamilyStepOfLeaves
import Definitions.hex_ea.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqFam
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_29.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericRowFamilyStepOfLeavesStatement
import Theorems.hex_e2.hex_51.Thm_GlobalTheory_SnFam_Gen_stepFamG_of_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SnFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ D : Formalism.BasicNotions.D7, 4 * D.R.rS + 7 ≤ D.R.k → Formalism.L2.SG.FamDefs.LocalLowerBoundAllCosets D.R.k D.R.rS 9) → Formalism.L2.SG.FamDefs.HTie → FamGen → FamilyWeightSumUnfoldingIdentity → WeightsFam → FamilyGroupSumFactorsWeightAmplitude → ExistFam → Formalism.L2.SG.Pf.MainEqFam.StepFamG := by
  first | exact @GlobalTheory.SnFam.Gen.stepFamG_of_fam | exact GlobalTheory.SnFam.Gen.stepFamG_of_fam | (intros; apply GlobalTheory.SnFam.Gen.stepFamG_of_fam <;> assumption)
end _root_.GlobalTheory.T
