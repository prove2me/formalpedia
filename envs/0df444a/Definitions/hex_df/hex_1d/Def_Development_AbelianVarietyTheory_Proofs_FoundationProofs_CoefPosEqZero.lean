-- Prove2me | Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:18.984921+00:00
-- url     : https://prove2.me/theorems/df1d3802-8055-4aae-9e91-d6b5ab003841
-- title:
--   Coef Pos Eq Zero
-- statement:
--   Definitions and structural lemmas for Coef Pos Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefPosEqZero.lean

import Mathlib
import Definitions.hex_f5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharDoubleSumPrimePowEvalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
namespace GlobalTheory.KummerEisensteinGalois.UnitPiece
variable {K : Type} [Field K] [CharZero K]
def primeTo (p m : ℕ) [NeZero p] : Finset (ZMod (p ^ m)) := univ.filter fun c => ¬ p ∣ c.val
end GlobalTheory.KummerEisensteinGalois.UnitPiece


