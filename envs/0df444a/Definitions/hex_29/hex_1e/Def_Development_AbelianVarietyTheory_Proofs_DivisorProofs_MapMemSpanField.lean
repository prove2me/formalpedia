-- Prove2me | Definitions.hex_29.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMemSpanField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMemSpanField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:29:35.166813+00:00
-- url     : https://prove2.me/theorems/291e609e-c74d-5844-846e-474534cb19e0
-- title:
--   Map Mem Span Field
-- statement:
--   Definitions and structural lemmas for Map Mem Span Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMemSpanField.lean

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.StandardLatticeSpan
open NumberField
variable {E E' : Type} [Field E] [Field E'] (f : E ≃+* E') {n : ℕ}
end GlobalTheory.StandardLatticeSpan


