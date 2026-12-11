-- Prove2me | solution 1 for Casey2026.prop5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:16:48.906144+00:00
-- url     : https://prove2.me/submissions/098e7474-b2f8-41df-ba1f-2e286ffd9294

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) (h : EJRPlus E W) : TwoFJRPlus E W := by
  classical
  intro ℓ hℓ1 hℓk
  let P : PaymentSystem V C := ⟨fun _ _ => 0, fun _ => 1⟩
  have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast hℓ1
  have hmax0 : ∀ (S : Finset C) (i : V), maxPay P S i ≤ 1 / (ℓ : ℚ) := by
    intro S i
    induction S using Finset.induction with
    | empty =>
      unfold maxPay
      simp only [Finset.fold_empty]
      positivity
    | insert a S ha ih =>
      unfold maxPay at ih ⊢
      rw [Finset.fold_insert ha]
      apply max_le _ ih
      show P.pay i a ≤ 1 / (ℓ : ℚ)
      show (0 : ℚ) ≤ 1 / (ℓ : ℚ)
      positivity
  refine ⟨P, ?_, ?_, ?_⟩
  · -- Supports
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c; exact le_refl 0
    · intro i; exact zero_le_one
    · intro i; apply Finset.sum_eq_zero; intro c _; rfl
    · intro i; show (1 : ℚ) + ∑ c, P.pay i c = 1; simp [P]
    · intro c _; apply Finset.sum_eq_zero; intro i _; rfl
  · -- Capped: every sum is 0 ≤ quota
    intro c _
    have h0 : (∑ i ∈ approversIn E Finset.univ c, P.pay i c) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rfl
    rw [h0]
    unfold quota
    apply div_nonneg <;> positivity
  · -- deviation power at level 2ℓ : argue by contradiction via EJR+
    intro c hc
    by_contra hcon
    push_neg at hcon
    set S := approversIn E (levelSet E W ℓ) c with hS
    have hmem : ∀ i ∈ S, sat E W i < ℓ ∧ c ∈ E.approves i := by
      intro i hi
      have hi' := hi
      simp only [hS, approversIn, Finset.mem_filter] at hi'
      have hsat : sat E W i < ℓ := by
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact hi'.1
      exact ⟨hsat, hi'.2⟩
    have hterm : ∀ i ∈ S, devPot E P W i (2 * ℓ) ≤ 1 / (ℓ : ℚ) := by
      intro i hi
      have hsat := (hmem i hi).1
      unfold devPot
      apply max_le _ (hmax0 W i)
      have hden : (ℓ : ℚ) ≤ ((2 * ℓ : ℕ) : ℚ) - (sat E W i : ℚ) := by
        have h1 : ((2 * ℓ : ℕ) : ℚ) = 2 * (ℓ : ℚ) := by push_cast; ring
        have h2 : (sat E W i : ℚ) < (ℓ : ℚ) := by exact_mod_cast hsat
        rw [h1]
        linarith
      have hrem : P.rem i = 1 := rfl
      rw [hrem]
      exact one_div_le_one_div_of_le hℓpos hden
    have hsumle : (∑ i ∈ S, devPot E P W i (2 * ℓ)) ≤ (S.card : ℚ) * (1 / (ℓ : ℚ)) := by
      calc (∑ i ∈ S, devPot E P W i (2 * ℓ))
          ≤ ∑ _i ∈ S, (1 / (ℓ : ℚ)) := Finset.sum_le_sum hterm
        _ = (S.card : ℚ) * (1 / (ℓ : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (ℓ : ℚ) * quota E ≤ (S.card : ℚ) := by
      have hle : quota E ≤ (S.card : ℚ) * (1 / (ℓ : ℚ)) := le_trans hcon hsumle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hℓpos)
      have hrw : (ℓ : ℚ) * ((S.card : ℚ) * (1 / (ℓ : ℚ))) = (S.card : ℚ) := by
        field_simp
      rw [hrw] at hmul
      exact hmul
    have hdev : IsEJRPlusDeviating E W ℓ S := by
      refine ⟨hcard, ?_, ?_⟩
      · intro i hi; exact (hmem i hi).1
      · exact ⟨c, hc, fun i hi => (hmem i hi).2⟩
    exact h ℓ hℓ1 hℓk S hdev
