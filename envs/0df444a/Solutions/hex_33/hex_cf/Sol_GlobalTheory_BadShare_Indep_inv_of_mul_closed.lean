-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.inv_of_mul_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:44:24.873201+00:00
-- url     : https://prove2.me/submissions/71c5d555-3574-4d45-b697-8864266deb1c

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
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution {G : Type} [Group G] [Finite G] (S : G → Prop) (h1 : S 1)
    (hm : ∀ a b, S a → S b → S (a * b)) (a : G) (ha : S a) : S a⁻¹ := by
  have hp : ∀ n : ℕ, S (a ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hm _ _ ih ha
  have hpos : 0 < orderOf a := orderOf_pos a
  have : a⁻¹ = a ^ (orderOf a - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  rw [this]; exact hp _
end GlobalTheory.BadShare.Indep
