-- Prove2me | Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
-- name    : SquareMaximality_ClosedWalk_Counts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:19:12.352169+00:00
-- url     : https://prove2.me/theorems/3263bfbe-c132-564f-834b-06bfa27f1cc8
-- title:
--   Counts
-- statement:
--   Definitions and structural lemmas for Counts, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def signValue : Bool → ℤ
  | true => 1
  | false => -1
@[simp] theorem signValue_true : signValue true = 1 := rfl
@[simp] theorem signValue_false : signValue false = -1 := rfl
theorem sum_signValue_eq_card {n : ℕ} (f : Fin n → Bool) :
    (∑ i, signValue (f i)) =
      2 * ((Finset.univ.filter fun i => f i).card : ℤ) - n := by
  classical
  rw [show (∑ i, signValue (f i)) =
      ∑ i, if f i then (1 : ℤ) else -1 by
        apply Finset.sum_congr rfl
        intro i _
        cases f i <;> rfl]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, mul_one]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => f i)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega
theorem first_sign_sum_eq {n : ℕ} (ω : Word n) :
    (∑ i, signValue (stepSignEquiv (ω i)).1) = (total ω).1 + (total ω).2 := by
  calc
    (∑ i, signValue (stepSignEquiv (ω i)).1) =
        ∑ i, ((ω i).vector.1 + (ω i).vector.2) := by
          apply Finset.sum_congr rfl
          intro i _
          cases ω i <;> rfl
    _ = (∑ i, (ω i).vector.1) + ∑ i, (ω i).vector.2 :=
      Finset.sum_add_distrib
    _ = (total ω).1 + (total ω).2 := by
      rw [total, Prod.fst_sum, Prod.snd_sum]
theorem second_sign_sum_eq {n : ℕ} (ω : Word n) :
    (∑ i, signValue (stepSignEquiv (ω i)).2) = (total ω).1 - (total ω).2 := by
  calc
    (∑ i, signValue (stepSignEquiv (ω i)).2) =
        ∑ i, ((ω i).vector.1 - (ω i).vector.2) := by
          apply Finset.sum_congr rfl
          intro i _
          cases ω i <;> rfl
    _ = (∑ i, (ω i).vector.1) - ∑ i, (ω i).vector.2 := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ = (total ω).1 - (total ω).2 := by
      rw [total, Prod.fst_sum, Prod.snd_sum]
theorem first_sign_sum_card {n : ℕ} (ω : Word n) :
    (∑ i, signValue (stepSignEquiv (ω i)).1) =
      2 * ((firstSignSet ω).card : ℤ) - n := by
  simpa only [firstSignSet] using
    (sum_signValue_eq_card (fun i => (stepSignEquiv (ω i)).1))
theorem second_sign_sum_card {n : ℕ} (ω : Word n) :
    (∑ i, signValue (stepSignEquiv (ω i)).2) =
      2 * ((secondSignSet ω).card : ℤ) - n := by
  simpa only [secondSignSet] using
    (sum_signValue_eq_card (fun i => (stepSignEquiv (ω i)).2))
def IsBalanced {n : ℕ} (s : Finset (Fin n)) : Prop := 2 * s.card = n
theorem isClosed_iff_sign_sets_balanced {n : ℕ} (ω : Word n) :
    IsClosed ω ↔ IsBalanced (firstSignSet ω) ∧ IsBalanced (secondSignSet ω) := by
  constructor
  · intro h
    have hxy : (total ω).1 = 0 ∧ (total ω).2 = 0 := by
      constructor
      · simpa using congrArg Prod.fst h
      · simpa using congrArg Prod.snd h
    constructor
    · have hz : 2 * ((firstSignSet ω).card : ℤ) - n = 0 := by
        rw [← first_sign_sum_card, first_sign_sum_eq, hxy.1, hxy.2]
        simp
      exact_mod_cast (show 2 * (firstSignSet ω).card = n by omega)
    · have hz : 2 * ((secondSignSet ω).card : ℤ) - n = 0 := by
        rw [← second_sign_sum_card, second_sign_sum_eq, hxy.1, hxy.2]
        simp
      exact_mod_cast (show 2 * (secondSignSet ω).card = n by omega)
  · rintro ⟨hfirst, hsecond⟩
    have hfirstZ : 2 * ((firstSignSet ω).card : ℤ) - n = 0 := by
      rw [sub_eq_zero]
      exact_mod_cast hfirst
    have hsecondZ : 2 * ((secondSignSet ω).card : ℤ) - n = 0 := by
      rw [sub_eq_zero]
      exact_mod_cast hsecond
    have hsum : (total ω).1 + (total ω).2 = 0 := by
      rw [← first_sign_sum_eq, first_sign_sum_card]
      exact hfirstZ
    have hdiff : (total ω).1 - (total ω).2 = 0 := by
      rw [← second_sign_sum_eq, second_sign_sum_card]
      exact hsecondZ
    apply Prod.ext
    · change (total ω).1 = 0
      omega
    · change (total ω).2 = 0
      omega
theorem balanced_even_iff_card {a : ℕ} (s : Finset (Fin (2 * a))) :
    IsBalanced s ↔ s.card = a := by
  simp only [IsBalanced]
  omega
def closedEvenEquiv (a : ℕ) :
    { ω : Word (2 * a) // IsClosed ω } ≃
      { s : Finset (Fin (2 * a)) // s.card = a } ×
        { s : Finset (Fin (2 * a)) // s.card = a } :=
  ((wordEquivSignSets (2 * a)).subtypeEquiv fun ω => by
      rw [isClosed_iff_sign_sets_balanced]
      exact and_congr (balanced_even_iff_card _) (balanced_even_iff_card _)).trans
    Equiv.subtypeProdEquivProd
end ClosedWalk
end SquareMaximality


