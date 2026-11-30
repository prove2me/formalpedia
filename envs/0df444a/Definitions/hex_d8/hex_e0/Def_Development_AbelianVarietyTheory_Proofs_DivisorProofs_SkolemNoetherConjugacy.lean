-- Prove2me | Definitions.hex_d8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkolemNoetherConjugacy
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkolemNoetherConjugacy
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:38.694007+00:00
-- url     : https://prove2.me/theorems/d8e0c69e-3693-5009-aa4a-8a02e2b9c370
-- title:
--   Skolem Noether Conjugacy
-- statement:
--   Definitions and structural lemmas for Skolem Noether Conjugacy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkolemNoetherConjugacy.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitConjOfMinpolyEq
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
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
namespace GlobalTheory.LKCx
end GlobalTheory.LKCx


