-- Prove2me | Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralAndArchimedeanBounds
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralAndArchimedeanBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:20:11.516029+00:00
-- url     : https://prove2.me/theorems/a8378a80-c4d1-5433-9d78-4a516e1bab74
-- title:
--   Integral And Archimedean Bounds
-- statement:
--   Definitions and structural lemmas for Integral And Archimedean Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralAndArchimedeanBounds.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_46.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassSumDenominatorBoundOfCmThetaHypothesesStatement
import Definitions.hex_f5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmThetaStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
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
namespace GlobalTheory.NormSum
end GlobalTheory.NormSum


