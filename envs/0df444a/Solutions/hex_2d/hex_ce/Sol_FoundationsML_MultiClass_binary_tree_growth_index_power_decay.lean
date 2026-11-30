-- Prove2me | solution 1 for FoundationsML.MultiClass.binary_tree_growth_index_power_decay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:51.999141+00:00
-- url     : https://prove2.me/submissions/92ac0e81-9df6-44cd-ad85-b0ba68862a77

import Mathlib

open Finset

theorem solution (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : (t : ℕ) → Fin (t + 1) → ℝ)
    (hx0 : ∀ t l, 0 ≤ x t l) (hI0 : ∑ l, x 0 l ≤ 1) (ℓ : (t : ℕ) → Fin (t + 1))
    (hmax : ∀ t l, x t l ≤ x t (ℓ t))
    (hstep : ∀ t, ∑ l, x (t + 1) l ≤ ∑ l, x t l - γ * x t (ℓ t)) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    ∀ t : ℕ, ∑ l, x t l ≤ e (t + 1) ∧ e (t + 1) ≤ ((t : ℝ) + 1) ^ (-γ) := by
  intro e
  have hfac : ∀ i : ℕ, 0 ≤ 1 - γ / ((i : ℝ) + 1) := by
    intro i
    have : γ / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    linarith
  have he_succ : ∀ t : ℕ, e (t + 2) = e (t + 1) * (1 - γ / ((t : ℝ) + 1)) := by
    intro t; simp only [e, show t + 2 - 1 = t + 1 by omega, show t + 1 - 1 = t by omega,
      prod_range_succ]
  -- max ≥ average
  have hred : ∀ t, ∑ l, x (t + 1) l ≤ (1 - γ / ((t : ℝ) + 1)) * ∑ l, x t l := by
    intro t
    have havg : ∑ l, x t l ≤ ((t : ℝ) + 1) * x t (ℓ t) := by
      calc ∑ l, x t l ≤ ∑ _l : Fin (t + 1), x t (ℓ t) := sum_le_sum fun l _ => hmax t l
        _ = ((t : ℝ) + 1) * x t (ℓ t) := by simp
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have : γ / ((t : ℝ) + 1) * ∑ l, x t l ≤ γ * x t (ℓ t) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have := hstep t
    nlinarith
  have hbound : ∀ t, ∑ l, x t l ≤ e (t + 1) := by
    intro t
    induction t with
    | zero => simpa [e] using hI0
    | succ t ih =>
      rw [he_succ]
      calc ∑ l, x (t + 1) l ≤ (1 - γ / ((t : ℝ) + 1)) * ∑ l, x t l := hred t
        _ ≤ (1 - γ / ((t : ℝ) + 1)) * e (t + 1) := mul_le_mul_of_nonneg_left ih (hfac t)
        _ = e (t + 1) * (1 - γ / ((t : ℝ) + 1)) := mul_comm _ _
  refine fun t => ⟨hbound t, ?_⟩
  -- e(t+1) ≤ exp(-γ H_t) ≤ (t+1)^(-γ)
  have h1 : e (t + 1) ≤ ∏ i ∈ range t, Real.exp (-(γ / ((i : ℝ) + 1))) := by
    simp only [e, show t + 1 - 1 = t by omega]
    refine prod_le_prod (fun i _ => hfac i) fun i _ => ?_
    have := Real.add_one_le_exp (-(γ / ((i : ℝ) + 1))); linarith
  have h2 : ∏ i ∈ range t, Real.exp (-(γ / ((i : ℝ) + 1))) = Real.exp (-(γ * (harmonic t : ℝ))) := by
    rw [← Real.exp_sum]; congr 1
    simp only [harmonic, Rat.cast_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  have h3 : Real.log ((t : ℝ) + 1) ≤ (harmonic t : ℝ) := by
    have := log_add_one_le_harmonic t; push_cast at this; exact this
  have h4 : ((t : ℝ) + 1) ^ (-γ) = Real.exp (-(γ * Real.log ((t : ℝ) + 1))) := by
    rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
  rw [h4]
  refine h1.trans (h2 ▸ Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left h3 hγ0
  linarith
