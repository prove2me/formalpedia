-- Prove2me | solution 2 for GlobalTheory.T.theta_cube_relation_integral_formalGroup_biadditive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:24:42.468602+00:00
-- url     : https://prove2.me/submissions/3b89912d-e3dc-423d-85f8-84ee917a22d8

import Mathlib
import Definitions.hex_56.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditive
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditiveStatement
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_ThetaCube_cube_addInt_beBiadd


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
theorem _root_.solution : ∀ D : D7, GL3Theta.cube D ∧ GL3Theta.addInt D ∧ GL3Theta.beBiadd D := by
  first | exact @GlobalTheory.ThetaCube.cube_addInt_beBiadd | exact GlobalTheory.ThetaCube.cube_addInt_beBiadd | (intros; apply GlobalTheory.ThetaCube.cube_addInt_beBiadd <;> assumption)
end _root_.GlobalTheory.T
