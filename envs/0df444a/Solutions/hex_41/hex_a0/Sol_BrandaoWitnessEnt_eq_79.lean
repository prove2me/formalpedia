-- Prove2me | solution 1 for BrandaoWitnessEnt.eq_79
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:42:13.75025+00:00
-- url     : https://prove2.me/submissions/35cab085-55b2-43fa-8c14-4fc9c60a47e5

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

theorem w14_BrandaoWitnessEnt_eq_79_wit (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ c : Fin (n + 2) → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ 2 = 1 ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (8 * δ) * ((∑ i, c i) - 1) ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (8 * δ) * ((∑ i, c i) ^ 2 - 1) := by
  set ε : ℝ := δ ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 64 := by rw [hε]; nlinarith
  have ht0 : 0 < 1 - ε ^ 2 := by nlinarith
  set a : ℝ := Real.sqrt (1 - ε ^ 2) with ha
  have ha2 : a ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt ht0.le
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hale : 1 - ε ^ 2 ≤ a := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h1 : Real.negMulLog (a ^ 2) ≤ ε ^ 2 := by
    rw [ha2, Real.negMulLog]
    have := Real.one_sub_inv_le_log_of_pos ht0
    have h2 : (1 - ε ^ 2) * (1 - (1 - ε ^ 2)⁻¹) ≤ (1 - ε ^ 2) * Real.log (1 - ε ^ 2) :=
      mul_le_mul_of_nonneg_left this ht0.le
    have h3 : (1 - ε ^ 2) * (1 - (1 - ε ^ 2)⁻¹) = - ε ^ 2 := by
      field_simp
      ring
    linarith
  have h2 : Real.negMulLog (ε ^ 2) ≤ 4 * δ ^ 3 - 4 * δ ^ 4 := by
    have e : ε ^ 2 = δ ^ 4 := by rw [hε]; ring
    rw [e, Real.negMulLog, Real.log_pow]
    have := Real.one_sub_inv_le_log_of_pos hδ
    have h3 : δ ^ 4 * (4 * (1 - δ⁻¹)) ≤ δ ^ 4 * (4 * Real.log δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : δ ^ 4 * (4 * (1 - δ⁻¹)) = 4 * δ ^ 4 - 4 * δ ^ 3 := by
      field_simp
    push_cast
    linarith
  refine ⟨fun i => if i.val = 0 then a else if i.val = 1 then ε else 0, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    dsimp only
    split_ifs <;> first | linarith | (exfalso; omega) | nlinarith
  · intro i
    dsimp only
    split_ifs <;> linarith
  · simp [Fin.sum_univ_succ, ha2]
  · have hs : ∑ i : Fin (n + 2), (if i.val = 0 then a else if i.val = 1 then ε else 0) = a + ε := by
      simp [Fin.sum_univ_succ]
    have hn : ∑ i : Fin (n + 2), Real.negMulLog ((if i.val = 0 then a else if i.val = 1 then ε else 0) ^ 2)
        = Real.negMulLog (a ^ 2) + Real.negMulLog (ε ^ 2) := by
      simp [Fin.sum_univ_succ]
    rw [hs, hn]
    have hd3 : 0 < δ ^ 3 := by positivity
    have hd4 : 0 < δ ^ 4 := by positivity
    have e : ε ^ 2 = δ ^ 4 := by rw [hε]; ring
    have key : ε ^ 2 + (4 * δ ^ 3 - 4 * δ ^ 4) < 8 * δ * (a + ε - 1) := by
      have : 8 * δ * (δ ^ 2 - δ ^ 4) ≤ 8 * δ * (a + ε - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [e] at hale; rw [hε]; linarith
      have h5 : δ ^ 5 < δ ^ 3 / 64 := by
        have : δ ^ 5 = δ ^ 3 * δ ^ 2 := by ring
        rw [this]; nlinarith
      rw [e]; nlinarith
    have hsge : 1 ≤ a + ε := by
      rw [e] at hale; rw [hε]; nlinarith
    constructor
    · linarith
    · have : 8 * δ * (a + ε - 1) ≤ 8 * δ * ((a + ε) ^ 2 - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      linarith

theorem solution :
    (∀ d : ℕ, d ≤ 2 → ∀ c : Fin d → ℝ, Antitone c → (∀ i, 0 ≤ c i) → ∑ i, c i ^ 2 = 1 →
      (Real.log d - 1) / d * ((∑ i, c i) - 1) ≤ ∑ i, Real.negMulLog (c i ^ 2)) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ c : Fin d → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ 2 = 1 ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (Real.log d - 1) / d * ((∑ i, c i) - 1)) ∧
    (∀ d : ℕ, d ≤ 2 → ∀ c : Fin d → ℝ, Antitone c → (∀ i, 0 ≤ c i) → ∑ i, c i ^ 2 = 1 →
      (Real.log d - 1) / d * ((∑ i, c i) ^ 2 - 1) ≤ ∑ i, Real.negMulLog (c i ^ 2)) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ c : Fin d → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ 2 = 1 ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (Real.log d - 1) / d * ((∑ i, c i) ^ 2 - 1)) := by
  have small : ∀ d : ℕ, d ≤ 2 → ∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i ^ 2 = 1 →
      (0 ≤ ∑ i, Real.negMulLog (c i ^ 2)) ∧
      ((Real.log d - 1) / d * ((∑ i, c i) - 1) ≤ 0) ∧
      ((Real.log d - 1) / d * ((∑ i, c i) ^ 2 - 1) ≤ 0) := by
    intro d hd c hc hs
    have hle : ∀ i, c i ^ 2 ≤ 1 := by
      intro i
      rw [← hs]
      exact Finset.single_le_sum (f := fun i => c i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    refine ⟨Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (sq_nonneg _) (hle i), ?_⟩
    interval_cases d
    · simp at hs
    · simp only [Fin.sum_univ_one] at hs ⊢
      have : c 0 = 1 := by
        have := hc 0
        nlinarith
      simp [this]
    · rw [Fin.sum_univ_two] at hs
      rw [Fin.sum_univ_two]
      have h0 := hc 0
      have h1 := hc 1
      have hl : Real.log ((2 : ℕ) : ℝ) - 1 ≤ 0 := by
        have := Real.log_two_lt_d9
        push_cast
        linarith
      have hK : (Real.log ((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hl (by positivity)
      have hsum : 1 ≤ c 0 + c 1 := by nlinarith [mul_nonneg h0 h1]
      exact ⟨mul_nonpos_of_nonpos_of_nonneg hK (by linarith),
        mul_nonpos_of_nonpos_of_nonneg hK (by nlinarith)⟩
  have big : ∀ d : ℕ, 3 ≤ d → ∃ c : Fin d → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ 2 = 1 ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (Real.log d - 1) / d * ((∑ i, c i) - 1) ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (Real.log d - 1) / d * ((∑ i, c i) ^ 2 - 1) := by
    intro d hd
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    set K : ℝ := (Real.log ((n + 2 : ℕ) : ℝ) - 1) / ((n + 2 : ℕ) : ℝ) with hK
    have hdpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hd3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hd
    have hlog : 1 < Real.log ((n + 2 : ℕ) : ℝ) := by
      rw [Real.lt_log_iff_exp_lt hdpos]
      have := Real.exp_one_lt_d9
      linarith
    have hK0 : 0 < K := div_pos (by linarith) hdpos
    have hK1 : K < 1 := by
      rw [hK, div_lt_one hdpos]
      have := Real.log_le_sub_one_of_pos hdpos
      linarith
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := w14_BrandaoWitnessEnt_eq_79_wit n (K / 8) (by linarith) (by linarith)
    have e : 8 * (K / 8) = K := by ring
    rw [e] at h4 h5
    exact ⟨c, h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd c _ hc hs
    obtain ⟨a, b, _⟩ := small d hd c hc hs
    linarith
  · intro d hd
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := big d hd
    exact ⟨c, h1, h2, h3, h4⟩
  · intro d hd c _ hc hs
    obtain ⟨a, _, b⟩ := small d hd c hc hs
    linarith
  · intro d hd
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := big d hd
    exact ⟨c, h1, h2, h3, h5⟩
