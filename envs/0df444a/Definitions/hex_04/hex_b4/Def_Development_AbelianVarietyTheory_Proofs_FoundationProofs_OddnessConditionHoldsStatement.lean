-- Prove2me | Definitions.hex_04.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHoldsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHoldsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:10:03.284941+00:00
-- url     : https://prove2.me/theorems/04b47ebb-bc3a-51cd-9215-6b983eb06497
-- title:
--   Oddness Condition Holds Statement
-- statement:
--   Definitions and structural lemmas for Oddness Condition Holds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddnessConditionHoldsStatement.lean

import Mathlib
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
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


