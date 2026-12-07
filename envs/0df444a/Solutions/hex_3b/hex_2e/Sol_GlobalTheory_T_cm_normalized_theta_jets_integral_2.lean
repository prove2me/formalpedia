-- Prove2me | solution 2 for GlobalTheory.T.cm_normalized_theta_jets_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:41.992989+00:00
-- url     : https://prove2.me/submissions/20b1f89d-1593-448c-a2a7-14bd1e3eb7be

import Mathlib
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegral
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegralStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_61.hex_08.Thm_GlobalTheory_ThetaJets_jetsPh_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GL3Theta.jetsPh D := by
  first | exact @GlobalTheory.ThetaJets.jetsPh_all | exact GlobalTheory.ThetaJets.jetsPh_all | (intros; apply GlobalTheory.ThetaJets.jetsPh_all <;> assumption)
end _root_.GlobalTheory.T
