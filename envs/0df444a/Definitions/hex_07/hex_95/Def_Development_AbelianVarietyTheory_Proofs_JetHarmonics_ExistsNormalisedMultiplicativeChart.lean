-- Prove2me | Definitions.hex_07.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:56:27.468904+00:00
-- url     : https://prove2.me/theorems/07957d02-26d6-55b4-9377-01c5a4630103
-- title:
--   Exists Normalised Multiplicative Chart
-- statement:
--   Definitions and structural lemmas for Exists Normalised Multiplicative Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedMultiplicativeChart.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomOne.Norm
variable {q : ℕ} [hq : Fact q.Prime]
noncomputable def rt (q n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((q ^ n : ℕ) : ℂ))
section
variable {d : ℕ} (hd : d.Prime) (h16 : d % 16 = 7) (hs : Split d q)
include hd h16 hs
end
end GlobalTheory.MomOne.Norm


