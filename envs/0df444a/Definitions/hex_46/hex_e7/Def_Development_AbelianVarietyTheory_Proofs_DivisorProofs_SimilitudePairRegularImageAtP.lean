-- Prove2me | Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:41.269263+00:00
-- url     : https://prove2.me/theorems/46e7a3b3-bbeb-55eb-9a46-57bcb42765f9
-- title:
--   Similitude Pair Regular Image At P
-- statement:
--   Definitions and structural lemmas for Similitude Pair Regular Image At P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudePairRegularImageAtP.lean

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
namespace GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKMid


