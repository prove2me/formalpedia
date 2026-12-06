-- Prove2me | Definitions.hex_46.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassSumDenominatorBoundOfCmThetaHypothesesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassSumDenominatorBoundOfCmThetaHypothesesStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:05:40.945807+00:00
-- url     : https://prove2.me/theorems/46657a44-1c87-5914-8401-78d7b556a228
-- title:
--   Class Sum Denominator Bound Of Cm Theta Hypotheses Statement
-- statement:
--   Definitions and structural lemmas for Class Sum Denominator Bound Of Cm Theta Hypotheses Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassSumDenominatorBoundOfCmThetaHypothesesStatement.lean

import Mathlib
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassSumDenominatorBoundOfCmThetaHypotheses
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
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


