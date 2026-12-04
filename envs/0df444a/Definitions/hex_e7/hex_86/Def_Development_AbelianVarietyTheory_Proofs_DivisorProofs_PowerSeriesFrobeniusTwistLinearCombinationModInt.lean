-- Prove2me | Definitions.hex_e7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesFrobeniusTwistLinearCombinationModInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesFrobeniusTwistLinearCombinationModInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:41.44229+00:00
-- url     : https://prove2.me/theorems/e786398b-e447-5657-966c-c47e3708ebfb
-- title:
--   Power Series Frobenius Twist Linear Combination Mod Int
-- statement:
--   Definitions and structural lemmas for Power Series Frobenius Twist Linear Combination Mod Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesFrobeniusTwistLinearCombinationModInt.lean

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
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.FrobStep
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
end GlobalTheory.FrobStep


