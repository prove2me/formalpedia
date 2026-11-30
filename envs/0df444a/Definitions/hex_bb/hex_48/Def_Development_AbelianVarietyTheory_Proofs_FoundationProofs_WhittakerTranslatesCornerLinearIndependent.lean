-- Prove2me | Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:33:55.683661+00:00
-- url     : https://prove2.me/theorems/bb48768a-5aab-487d-a1ee-922a2b1aecc7
-- title:
--   Whittaker Translates Corner Linear Independent
-- statement:
--   Definitions and structural lemmas for Whittaker Translates Corner Linear Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean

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
namespace GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
def RowUp (k : ℕ) (h : GG g N) : Prop :=
  ∀ a : Fin N, k ≤ (a : ℕ) → h.val a a = 1 ∧ ∀ b, b < a → h.val a b = 0
def Corner (k : ℕ) (h : GG g N) : Prop :=
  ∀ a b : Fin N, (k ≤ (a : ℕ) ∨ k ≤ (b : ℕ)) → h.val a b = if a = b then 1 else 0
def colElt (n : Fin N) (w : Fin N → ZMod g) (hw : w n = 0) : GG g N where
  val := 1 + Matrix.vecMulVec w (Pi.single n 1)
  inv := 1 - Matrix.vecMulVec w (Pi.single n 1)
  val_inv := by
    have : Matrix.vecMulVec w (Pi.single n (1 : ZMod g)) * Matrix.vecMulVec w (Pi.single n (1 : ZMod g)) = 0 := by
      rw [Matrix.vecMulVec_mul_vecMulVec]; simp [hw]
    rw [add_mul, mul_sub, mul_sub, this]; simp
  inv_val := by
    have : Matrix.vecMulVec w (Pi.single n (1 : ZMod g)) * Matrix.vecMulVec w (Pi.single n (1 : ZMod g)) = 0 := by
      rw [Matrix.vecMulVec_mul_vecMulVec]; simp [hw]
    rw [sub_mul, mul_add, mul_add, this]; simp
end GlobalTheory.BadShare.Indep


