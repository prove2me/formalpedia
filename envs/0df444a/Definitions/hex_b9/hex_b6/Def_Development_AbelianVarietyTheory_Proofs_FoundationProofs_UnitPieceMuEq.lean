-- Prove2me | Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitPieceMuEq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitPieceMuEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:15:55.493471+00:00
-- url     : https://prove2.me/theorems/b9b6ea71-8dca-555c-bf84-fcc6258a3a59
-- title:
--   Unit Piece Mu Eq
-- statement:
--   Definitions and structural lemmas for Unit Piece Mu Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitPieceMuEq.lean

import Mathlib
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Definitions.hex_0b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
namespace GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]
end GlobalTheory.KummerEisensteinGalois.UnitPieceMu


