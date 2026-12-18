-- Prove2me | solution 1 for GlobalTheory.T.covering_lambda_invariant_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:02:51.188582+00:00
-- url     : https://prove2.me/submissions/eeeb4f80-ca1a-446d-be1d-46e9af1e77f9

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaBoundFromMeasure
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_f2.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_IntegralCuspSlopePowerBound
import Definitions.hex_71.hex_be.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TamagawaPeterssonLambdaSqNonneg
import Definitions.hex_47.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaBoundFromMeasureStatement
import Definitions.hex_fc.hex_69.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringLambdaInvariantBound
import Theorems.hex_3d.hex_14.Thm_GlobalTheory_CovTop_LamAll_covering_lambda_all_places
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → Gram → Meas → abelian₂ := by
  first | exact @_root_.GlobalTheory.CovTop.LamAll.covering_lambda_all_places | exact _root_.GlobalTheory.CovTop.LamAll.covering_lambda_all_places | (intros; apply _root_.GlobalTheory.CovTop.LamAll.covering_lambda_all_places <;> assumption)
end _root_.GlobalTheory.T
