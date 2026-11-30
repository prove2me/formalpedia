-- Prove2me | Definitions.hex_21.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjOfRelSimilitudePairsSameForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjOfRelSimilitudePairsSameForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T22:13:05.700171+00:00
-- url     : https://prove2.me/theorems/21ddac68-fbc8-5fa2-a3c4-b9949c1f71de
-- title:
--   Exists Conj Of Rel Similitude Pairs Same Form
-- statement:
--   Definitions and structural lemmas for Exists Conj Of Rel Similitude Pairs Same Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjOfRelSimilitudePairsSameForm.lean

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
namespace GlobalTheory.LKCx.ConjR
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKCx.ConjR
end


