-- Prove2me | Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegralStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:57:50.378864+00:00
-- url     : https://prove2.me/theorems/a9c64f32-2720-52d0-ac02-c6e4e844ea0c
-- title:
--   Cm Normalized Theta Jets Integral Statement
-- statement:
--   Definitions and structural lemmas for Cm Normalized Theta Jets Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmNormalizedThetaJetsIntegralStatement.lean

import Mathlib
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegral
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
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


