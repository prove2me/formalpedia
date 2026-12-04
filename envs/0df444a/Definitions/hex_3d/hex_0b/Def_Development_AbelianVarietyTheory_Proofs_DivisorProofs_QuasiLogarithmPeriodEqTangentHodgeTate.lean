-- Prove2me | Definitions.hex_3d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodEqTangentHodgeTate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodEqTangentHodgeTate
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:38:31.475606+00:00
-- url     : https://prove2.me/theorems/3d0b84c1-f33c-5258-a304-86ade30fd9bd
-- title:
--   Quasi Logarithm Period Eq Tangent Hodge Tate
-- statement:
--   Definitions and structural lemmas for Quasi Logarithm Period Eq Tangent Hodge Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmPeriodEqTangentHodgeTate.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ed.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPower
import Definitions.hex_71.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEvaluationSubstCompatibleThickening
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_8b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLogPeriod
variable {p : ℕ} {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type} [Fintype σ]
  [DecidableEq σ]
end GlobalTheory.QLogPeriod


