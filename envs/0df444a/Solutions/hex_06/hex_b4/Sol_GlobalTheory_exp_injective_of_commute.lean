-- Prove2me | solution 1 for GlobalTheory.exp_injective_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:51.806934+00:00
-- url     : https://prove2.me/submissions/10d83362-27c8-4259-b81c-a8043394ec80

import Mathlib
import Definitions.hex_dd.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommuting
import Theorems.hex_94.hex_c1.Thm_GlobalTheory_eq_zero_of_isNilpotent_of_exp_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset
namespace GlobalTheory
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℚ A] (a b : A), Commute a b →
    IsNilpotent a → IsNilpotent b → IsNilpotent.exp a = IsNilpotent.exp b → a = b := by
  intro A _ _ a b hab ha hb h
  have hm : IsNilpotent (a - b) := hab.isNilpotent_sub ha hb
  have hc : Commute (a - b) b := (hab.sub_left (Commute.refl b))
  have h1 : IsNilpotent.exp (a - b) * IsNilpotent.exp b = 1 * IsNilpotent.exp b := by
    rw [← IsNilpotent.exp_add_of_commute hc hm hb, sub_add_cancel, h, one_mul]
  have h2 : IsNilpotent.exp (a - b) = 1 :=
    (IsNilpotent.isUnit_exp hb).mul_right_cancel h1
  exact sub_eq_zero.mp (eq_zero_of_isNilpotent_of_exp_eq_one hm h2)
end GlobalTheory
