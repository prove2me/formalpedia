-- Prove2me | Definitions.hex_a9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishOfTrivialFlags
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishOfTrivialFlags
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:11:48.546321+00:00
-- url     : https://prove2.me/theorems/a92458a9-a807-5d64-8527-daa74e1d634a
-- title:
--   Power Sums Vanish Of Trivial Flags
-- statement:
--   Definitions and structural lemmas for Power Sums Vanish Of Trivial Flags, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumsVanishOfTrivialFlags.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.CoordArch
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.CoordArch


