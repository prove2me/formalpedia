-- Prove2me | Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembershipStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembershipStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:04:20.280745+00:00
-- url     : https://prove2.me/theorems/a00451d3-1b63-5c7f-852f-b12b103fafc5
-- title:
--   Rational Points Integral Points Membership Statement
-- statement:
--   Definitions and structural lemmas for Rational Points Integral Points Membership Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RationalPointsIntegralPointsMembershipStatement.lean

import Mathlib
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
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


