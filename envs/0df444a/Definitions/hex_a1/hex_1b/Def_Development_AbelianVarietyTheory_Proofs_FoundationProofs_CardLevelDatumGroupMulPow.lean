-- Prove2me | Definitions.hex_a1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:26:43.898868+00:00
-- url     : https://prove2.me/theorems/a11b0920-32a4-5389-bab4-e3096469f022
-- title:
--   Card Level Datum Group Mul Pow
-- statement:
--   Definitions and structural lemmas for Card Level Datum Group Mul Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardLevelDatumGroupMulPow.lean

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
namespace GlobalTheory.BadShare
def levMat {g N : ℕ} (S : Finset (Fin N × Fin N)) (f : S → ZMod g) : Matrix (Fin N) (Fin N) (ZMod g) :=
  fun a b => if h : (a, b) ∈ S then f ⟨(a, b), h⟩ else if a = b then 1 else 0
end GlobalTheory.BadShare


