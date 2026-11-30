-- Prove2me | Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:35.951119+00:00
-- url     : https://prove2.me/theorems/1782b7e7-96fb-5322-b919-c07c52a55d68
-- title:
--   Small Point Multiplicative Coordinate Exists Unique
-- statement:
--   Definitions and structural lemmas for Small Point Multiplicative Coordinate Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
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
noncomputable section
namespace GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
def cub (W : WeierstrassCurve ℂ_[q]) (u : ℂ_[q]) : ℂ_[q]⟦X⟧ :=
  PowerSeries.mk fun n => if n = 1 then 1 - (W.a₁ * u + W.a₂ * u ^ 2) else
    if n = 2 then -(W.a₃ + W.a₄ * u) else if n = 3 then -W.a₆ else 0
variable {M : Mdl q}
end GlobalTheory.MomOne.SmallPt


