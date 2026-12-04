-- Prove2me | Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:36.512771+00:00
-- url     : https://prove2.me/theorems/991b3724-a1a1-592f-9bf0-76b81cbc9434
-- title:
--   Frobenius Xi Eq PMul Unit
-- statement:
--   Definitions and structural lemmas for Frobenius Xi Eq PMul Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusXiEqPMulUnit.lean

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
namespace GlobalTheory.QLog.BFrame
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
end GlobalTheory.QLog.BFrame


