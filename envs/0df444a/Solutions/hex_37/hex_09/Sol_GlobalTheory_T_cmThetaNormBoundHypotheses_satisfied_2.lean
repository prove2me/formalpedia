-- Prove2me | solution 2 for GlobalTheory.T.cmThetaNormBoundHypotheses_satisfied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:42.885815+00:00
-- url     : https://prove2.me/submissions/53e299a4-6ff4-444a-b8a6-1bc4c5c27b25

import Mathlib
import Definitions.hex_f4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfied
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_08.hex_a7.Thm_GlobalTheory_NormSum_inp_all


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
theorem _root_.solution : ∀ D, Inp D := by
  first | exact @GlobalTheory.NormSum.inp_all | exact GlobalTheory.NormSum.inp_all | (intros; apply GlobalTheory.NormSum.inp_all <;> assumption)
end _root_.GlobalTheory.T
