-- Prove2me | Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:45:04.365469+00:00
-- url     : https://prove2.me/theorems/2c31428b-0521-51dd-9134-be055410445b
-- title:
--   Norm Jet Exp Neg Mul Le
-- statement:
--   Definitions and structural lemmas for Norm Jet Exp Neg Mul Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormJetExpNegMulLe.lean

import Mathlib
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
namespace GlobalTheory.ExpJets
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.ExpJets


