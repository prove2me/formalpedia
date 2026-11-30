-- Prove2me | Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:28.229549+00:00
-- url     : https://prove2.me/theorems/11540d4a-e5c9-5b6b-8618-8eaf98b2dd3d
-- title:
--   Similitude Pair Gram Inv Congruent
-- statement:
--   Definitions and structural lemmas for Similitude Pair Gram Inv Congruent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudePairGramInvCongruent.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKMid


