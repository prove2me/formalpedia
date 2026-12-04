-- Prove2me | Definitions.hex_84.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLinearCombinationZeroLeftAinfFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLinearCombinationZeroLeftAinfFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:41:37.387322+00:00
-- url     : https://prove2.me/theorems/84b04b34-b96c-5b9c-8acc-41d691cfafe0
-- title:
--   Frobenius Linear Combination Zero Left Ainf Frame
-- statement:
--   Definitions and structural lemmas for Frobenius Linear Combination Zero Left Ainf Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusLinearCombinationZeroLeftAinfFrame.lean

import Mathlib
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrobComb
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}
end GlobalTheory.FrobComb
open GlobalTheory.FrobComb


