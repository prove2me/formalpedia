-- Prove2me | solution 1 for GlobalTheory.GaussCount.subspaceCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:06.269923+00:00
-- url     : https://prove2.me/submissions/d7bc5566-916a-4cd3-8ae2-b2c023e8f48a

import Mathlib
import Definitions.hex_8d.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialFormula
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussBinomMulProd
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_eq_zero
import Theorems.hex_d6.hex_9c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_right
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GaussianBinomialFormula_gaussBinom_zero_succ
import Theorems.hex_cc.hex_74.Thm_GlobalTheory_SubspaceNumber_card_subspaces_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ


section
open Module GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula
namespace GlobalTheory.GaussCount
open Module in
private lemma cast_prod_pow_sub_pow_eq_prod_pow_mul_prod (q m a : ℕ) (hq : 0 < q) (h : a ≤ m) :
    ((∏ i ∈ Finset.range a, (q ^ m - q ^ i) : ℕ) : ℤ) =
      (∏ i ∈ Finset.range a, (q : ℤ) ^ i) * ∏ i ∈ Finset.range a, ((q : ℤ) ^ (m - i) - 1) := by
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq hi')]
  have e : (q : ℤ) ^ m = (q : ℤ) ^ i * (q : ℤ) ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  push_cast
  rw [e]
  ring
open Module in
private lemma gaussBinom_self (q n : ℕ) : _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom q n n = 1 := by
  induction n with
  | zero => exact _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right q 0
  | succ n ih =>
    rw [_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_succ_succ, _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_eq_zero q n (n + 1) (by omega),
      Nat.sub_self, pow_zero, ih]
    rfl
open Module in
private lemma gaussBinom_mul_prod_pow_succ_sub_one (q n a : ℕ) :
    (_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom q n a : ℤ) * ∏ i ∈ Finset.range a, ((q : ℤ) ^ (i + 1) - 1) =
      ∏ i ∈ Finset.range a, ((q : ℤ) ^ (n - i) - 1) := by
  induction n generalizing a with
  | zero =>
    rcases a with _ | a
    · simp [_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right]
    · rw [_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_succ, Finset.prod_range_succ']
      simp
  | succ n ih =>
    rcases a with _ | a
    · simp [_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_zero_right]
    · have h1 := ih (a + 1)
      have h2 := ih a
      rw [Finset.prod_range_succ, Finset.prod_range_succ] at h1
      have hB : (∏ i ∈ Finset.range a, ((q : ℤ) ^ (n - i) - 1)) *
          ((q : ℤ) ^ (n - a) * (q : ℤ) ^ (a + 1) - (q : ℤ) ^ (n + 1)) = 0 := by
        by_cases han : a ≤ n
        · rw [← pow_add, show n - a + (a + 1) = n + 1 by omega]
          ring
        · rw [Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr (by omega)) (by simp)]
          ring
      rw [_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_succ_succ, Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      push_cast
      linear_combination h1 + (q : ℤ) ^ (n - a) * ((q : ℤ) ^ (a + 1) - 1) * h2 + hB
open Module in
private lemma prod_pow_succ_sub_one_eq_prod_pow_sub (q n : ℕ) :
    ∏ i ∈ Finset.range n, ((q : ℤ) ^ (i + 1) - 1) = ∏ i ∈ Finset.range n, ((q : ℤ) ^ (n - i) - 1) := by
  simpa [gaussBinom_self] using gaussBinom_mul_prod_pow_succ_sub_one q n n
open Module in
private lemma prod_pow_succ_sub_one_ne_zero {q : ℕ} (hq : 1 < q) (n : ℕ) :
    ∏ i ∈ Finset.range n, ((q : ℤ) ^ (i + 1) - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  have : (1 : ℤ) < (q : ℤ) ^ (i + 1) := one_lt_pow₀ (by exact_mod_cast hq) (by omega)
  linarith
open Module in
private lemma card_submodule_finrank_eq_gaussBinom (k : Type) [Field k] [Finite k] (V : Type) [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (j : ℕ) :
    Nat.card {L : Submodule k V // finrank k L = j} =
      _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom (Nat.card k) (finrank k V) j := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  by_cases hj : j ≤ finrank k V
  · have h := _root_.GlobalTheory.SubspaceNumber.card_subspaces_mul k V j hj
    have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [Nat.cast_mul] at hZ
    rw [cast_prod_pow_sub_pow_eq_prod_pow_mul_prod (Nat.card k) j j (by omega) le_rfl,
      cast_prod_pow_sub_pow_eq_prod_pow_mul_prod (Nat.card k) _ j (by omega) hj,
      ← prod_pow_succ_sub_one_eq_prod_pow_sub (Nat.card k) j,
      ← gaussBinom_mul_prod_pow_succ_sub_one (Nat.card k) (finrank k V) j] at hZ
    have hQ : ∏ i ∈ Finset.range j, ((Nat.card k : ℕ) : ℤ) ^ i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (by exact_mod_cast (show Nat.card k ≠ 0 by omega))
    have hF := prod_pow_succ_sub_one_ne_zero hq j
    have key : (Nat.card {L : Submodule k V // finrank k L = j} : ℤ) =
        _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom (Nat.card k) (finrank k V) j := by
      apply mul_right_cancel₀ (mul_ne_zero hQ hF)
      linear_combination hZ
    exact_mod_cast key
  · rw [_root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom_eq_zero _ _ _ (by omega)]
    haveI : IsEmpty {L : Submodule k V // finrank k L = j} :=
      ⟨fun ⟨L, hL⟩ => by have := Submodule.finrank_le L; omega⟩
    exact Nat.card_of_isEmpty
end GlobalTheory.GaussCount
end

set_option autoImplicit false
open Module GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula
open GlobalTheory GlobalTheory.GaussCount
open Module
namespace GlobalTheory.GaussCount
namespace _root_.GlobalTheory.GaussCount
theorem _root_.solution : _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.SubspaceCount := by
  unfold _root_.GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.SubspaceCount
  intro k _ _ V _ _ _ j
  exact card_submodule_finrank_eq_gaussBinom k V j
end _root_.GlobalTheory.GaussCount
end GlobalTheory.GaussCount
