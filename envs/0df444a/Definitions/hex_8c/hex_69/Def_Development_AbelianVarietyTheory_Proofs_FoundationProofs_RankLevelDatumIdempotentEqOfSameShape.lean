-- Prove2me | Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:27:22.77413+00:00
-- url     : https://prove2.me/theorems/8c6907e1-f866-4c10-9c32-5d9dcebd4547
-- title:
--   Rank Level Datum Idempotent Eq Of Same Shape
-- statement:
--   Definitions and structural lemmas for Rank Level Datum Idempotent Eq Of Same Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankLevelDatumIdempotentEqOfSameShape.lean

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
namespace GlobalTheory.BadShare.CoDiag
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
def diagUnit (t : Fin N → (ZMod g)ˣ) : GG g N where
  val := Matrix.diagonal fun a => (t a : ZMod g)
  inv := Matrix.diagonal fun a => (((t a)⁻¹ : (ZMod g)ˣ) : ZMod g)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.mul_inv, Matrix.diagonal_one]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.inv_mul, Matrix.diagonal_one]
end GlobalTheory.BadShare.CoDiag


