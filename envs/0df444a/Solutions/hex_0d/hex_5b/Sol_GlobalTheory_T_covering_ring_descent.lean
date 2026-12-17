-- Prove2me | solution 1 for GlobalTheory.T.covering_ring_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:20:48.025466+00:00
-- url     : https://prove2.me/submissions/253aec19-e59c-4530-8935-4c91734675c2

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingBoundOfDeepGood
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_be.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingBoundOfDeepGoodStatement
import Definitions.hex_bf.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_RingOfCoveringDescent
import Theorems.hex_03.hex_ef.Thm_GlobalTheory_CovTop_RingStep_ring_of_covering_descent
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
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
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → Gram → DeepGood → Ring := by
  first | exact @_root_.GlobalTheory.CovTop.RingStep.ring_of_covering_descent | exact _root_.GlobalTheory.CovTop.RingStep.ring_of_covering_descent | (intros; apply _root_.GlobalTheory.CovTop.RingStep.ring_of_covering_descent <;> assumption)
end _root_.GlobalTheory.T
