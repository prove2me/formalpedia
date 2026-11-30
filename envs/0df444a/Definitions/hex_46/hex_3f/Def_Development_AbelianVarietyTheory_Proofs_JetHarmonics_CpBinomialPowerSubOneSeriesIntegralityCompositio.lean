-- Prove2me | Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:30:01.640011+00:00
-- url     : https://prove2.me/theorems/463fa719-46ad-4219-bc67-83db49ab19eb
-- title:
--   Cp Binomial Power Sub One Series Integrality Compositio
-- statement:
--   Definitions and structural lemmas for Cp Binomial Power Sub One Series Integrality Compositio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpBinomialPowerSubOneSeriesIntegralityCompositio.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]
def zcHom : ℤ_[q] →+* ℂ_[q] := (algebraMap ℚ_[q] ℂ_[q]).comp PadicInt.Coe.ringHom
end GlobalTheory.MomOne.MulSeries


