-- Prove2me | Definitions.hex_33.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBoundStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:52:33.668724+00:00
-- url     : https://prove2.me/theorems/3338ab4b-ea95-5f5b-b122-625ac421b7fa
-- title:
--   Padic Valuation Theta Kernel Jet Bound Statement
-- statement:
--   Definitions and structural lemmas for Padic Valuation Theta Kernel Jet Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicValuationThetaKernelJetBoundStatement.lean

import Mathlib
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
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


