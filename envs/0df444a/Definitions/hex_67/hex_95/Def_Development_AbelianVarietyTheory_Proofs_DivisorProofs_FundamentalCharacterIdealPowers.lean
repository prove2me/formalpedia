-- Prove2me | Definitions.hex_67.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalCharacterIdealPowers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalCharacterIdealPowers
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:16:47.504519+00:00
-- url     : https://prove2.me/theorems/67956b5b-e6ec-4c15-a706-c8b098a48e48
-- title:
--   Fundamental Character Ideal Powers
-- statement:
--   Definitions and structural lemmas for Fundamental Character Ideal Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalCharacterIdealPowers.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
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
namespace GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKCx


