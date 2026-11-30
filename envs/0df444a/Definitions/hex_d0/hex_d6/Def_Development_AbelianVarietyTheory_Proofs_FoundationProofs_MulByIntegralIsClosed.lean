-- Prove2me | Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulByIntegralIsClosed
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulByIntegralIsClosed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:03:48.236587+00:00
-- url     : https://prove2.me/theorems/d0d68950-f665-559b-894d-dd908fce5c6c
-- title:
--   Mul By Integral Is Closed
-- statement:
--   Definitions and structural lemmas for Mul By Integral Is Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulByIntegralIsClosed.lean

import Mathlib
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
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
end GlobalTheory


