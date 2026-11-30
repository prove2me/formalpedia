-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.corner_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:14.112801+00:00
-- url     : https://prove2.me/submissions/bda9e1eb-5ff2-4291-9085-0814fafa5946

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent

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
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution (k : ℕ) (h h' : GG g N) (H : Corner k h) (H' : Corner k h') : Corner k (h * h') := by
  intro a b hab
  rw [Units.val_mul, Matrix.mul_apply]
  rcases hab with ha | hb
  · rw [Finset.sum_eq_single a]
    · rw [H a a (Or.inl ha), H' a b (Or.inl ha)]; simp
    · intro c _ hc
      rw [H a c (Or.inl ha)]; simp [hc.symm]
    · simp
  · rw [Finset.sum_eq_single b]
    · rw [H a b (Or.inr hb), H' b b (Or.inr hb)]; simp
    · intro c _ hc
      rw [H' c b (Or.inr hb)]; simp [hc]
    · simp
end GlobalTheory.BadShare.Indep
