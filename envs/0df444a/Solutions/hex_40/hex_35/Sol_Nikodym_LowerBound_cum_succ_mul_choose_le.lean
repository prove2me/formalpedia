-- Prove2me | solution 1 for Nikodym.LowerBound.cum_succ_mul_choose_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:10.359721+00:00
-- url     : https://prove2.me/submissions/5d03b0de-ec13-4172-adf3-ff35f4e288e6

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Theorems.hex_51.hex_9b.Thm_Nikodym_LowerBound_cum_succ_mul_le
section
namespace Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
private lemma choose_succ_mul (t d : ℕ) :
    (t + 1 + d).choose d * (t + 1) = (t + d).choose d * (t + d + 1) := by
  rw [← Nat.choose_symm_add (a := t + 1) (b := d), show t + 1 + d = t + d + 1 by ring,
    ← Nat.add_one_mul_choose_eq, Nat.choose_symm_add, Nat.mul_comm]
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) (t : ℕ) :
    cum S (t + 1) * (t + d).choose d ≤ cum S t * (t + 1 + d).choose d := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos t)
  calc cum S (t + 1) * (t + d).choose d * (t + 1)
      = (t + d).choose d * ((t + 1) * cum S (t + 1)) := by ring
    _ ≤ (t + d).choose d * ((t + d + 1) * cum S t) :=
      Nat.mul_le_mul_left _ (cum_succ_mul_le S hS t)
    _ = cum S t * ((t + d).choose d * (t + d + 1)) := by ring
    _ = cum S t * (t + 1 + d).choose d * (t + 1) := by rw [← choose_succ_mul, Nat.mul_assoc]
end Nikodym.LowerBound
