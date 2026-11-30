-- Prove2me | Definitions.hex_b5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOne
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:11:06.169789+00:00
-- url     : https://prove2.me/theorems/b5115c0f-ce0e-4d6b-86fc-c2aab0c3b380
-- title:
--   Cp Series Bounded Theta Level Value One
-- statement:
--   Definitions and structural lemmas for Cp Series Bounded Theta Level Value One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CpSeriesBoundedThetaLevelValueOne.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPoles
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegral
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate Topology
namespace GlobalTheory.MomN.ThetaQuot
variable {q : ℕ} [Fact q.Prime]
end GlobalTheory.MomN.ThetaQuot


