-- Prove2me | Definitions.hex_44.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartNatMultipleEvalProperties
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartNatMultipleEvalProperties
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:15:55.403965+00:00
-- url     : https://prove2.me/theorems/44889a60-b0c8-5f8d-a025-45900aff53a8
-- title:
--   Formal Chart Nat Multiple Eval Properties
-- statement:
--   Definitions and structural lemmas for Formal Chart Nat Multiple Eval Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_b4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfFiniteProjectiveAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
namespace GlobalTheory.QLog.ChartMul
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
variable [IsAdicComplete (Ideal.span {(p : O)}) O]
end GlobalTheory.QLog.ChartMul


