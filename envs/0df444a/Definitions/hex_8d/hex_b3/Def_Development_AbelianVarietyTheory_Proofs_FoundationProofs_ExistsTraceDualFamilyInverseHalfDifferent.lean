-- Prove2me | Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceDualFamilyInverseHalfDifferent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:41:17.880684+00:00
-- url     : https://prove2.me/theorems/8db35bac-e0f7-4ed7-86ec-00e77e784565
-- title:
--   Exists Trace Dual Family Inverse Half Different
-- statement:
--   Definitions and structural lemmas for Exists Trace Dual Family Inverse Half Different, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTraceDualFamilyInverseHalfDifferent.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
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
namespace GlobalTheory
namespace TraceDualFamily
open scoped nonZeroDivisors
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
end TraceDualFamily
end GlobalTheory


