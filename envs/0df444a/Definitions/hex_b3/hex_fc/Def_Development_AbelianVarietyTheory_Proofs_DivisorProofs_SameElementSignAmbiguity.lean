-- Prove2me | Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:31.536513+00:00
-- url     : https://prove2.me/theorems/b3fc0d82-59d1-582a-afc2-de86c2d0135e
-- title:
--   Same Element Sign Ambiguity
-- statement:
--   Definitions and structural lemmas for Same Element Sign Ambiguity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameElementSignAmbiguity.lean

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
namespace GlobalTheory.LKMid.Pair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
end GlobalTheory.LKMid.Pair


