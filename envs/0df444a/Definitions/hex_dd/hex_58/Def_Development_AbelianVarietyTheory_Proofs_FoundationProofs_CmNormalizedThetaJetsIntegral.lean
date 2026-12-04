-- Prove2me | Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:26:35.268922+00:00
-- url     : https://prove2.me/theorems/dd58e3b7-f75c-52aa-9acd-e5b778b2634d
-- title:
--   Cm Normalized Theta Jets Integral
-- statement:
--   Definitions and structural lemmas for Cm Normalized Theta Jets Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmNormalizedThetaJetsIntegral.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_28.hex_d8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawHolds
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditiveStatement
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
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
namespace GlobalTheory.ThetaJets
end GlobalTheory.ThetaJets


