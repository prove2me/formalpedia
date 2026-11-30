-- Prove2me | solution 1 for Nikodym.LowerBound.cum_mul_choose_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:10:56.76029+00:00
-- url     : https://prove2.me/submissions/b188beac-233e-49a2-ad4e-ad4a669c3cac

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Theorems.hex_40.hex_35.Thm_Nikodym_LowerBound_cum_succ_mul_choose_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) {t u : ℕ} (htu : t ≤ u) :
    cum S u * (t + d).choose d ≤ cum S t * (u + d).choose d := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u htu ih =>
    have hadj := cum_succ_mul_choose_le S hS u
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (Nat.le_add_left d u))
    calc cum S (u + 1) * (t + d).choose d * (u + d).choose d
        = cum S (u + 1) * (u + d).choose d * (t + d).choose d := by ring
      _ ≤ cum S u * (u + 1 + d).choose d * (t + d).choose d := Nat.mul_le_mul_right _ hadj
      _ = cum S u * (t + d).choose d * (u + 1 + d).choose d := by ring
      _ ≤ cum S t * (u + d).choose d * (u + 1 + d).choose d := Nat.mul_le_mul_right _ ih
      _ = cum S t * (u + 1 + d).choose d * (u + d).choose d := by ring
end Nikodym.LowerBound
