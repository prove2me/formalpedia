-- Prove2me | Definitions.hex_f5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmThetaStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:53:28.966624+00:00
-- url     : https://prove2.me/theorems/f5085bf1-16e5-577c-8cde-e27e817d6d27
-- title:
--   Theta Jet Class Sum Archimedean Bound Of Cm Theta Statement
-- statement:
--   Definitions and structural lemmas for Theta Jet Class Sum Archimedean Bound Of Cm Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaJetClassSumArchimedeanBoundOfCmThetaStatement.lean

import Mathlib
import Definitions.hex_23.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmTheta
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


