-- Prove2me | solution 1 for ElliottHalberstam.sum_Ioc_div_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:02:48.606312+00:00
-- url     : https://prove2.me/submissions/a8d3a96b-a876-465e-b3f2-e6ec18bf53e7

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam
import Theorems.hex_37.hex_d2.Thm_ElliottHalberstam_sum_Ico_inv_mul_succ

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : ∀ r : ℕ, ∑ d ∈ Icc 1 r, a d ≤ α + β * (r : ℝ) ^ 2) {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (R : ℕ) :
    ∑ d ∈ Ioc Q₁ R, a d / d ≤ 2 * α / Q₁ + 2 * β * R := by
  set L : ℕ → ℝ := fun r ↦ ∑ d ∈ Icc 1 r, a d with hLdef
  have hQ₁r : (1 : ℝ) ≤ Q₁ := by exact_mod_cast hQ₁
  rcases lt_or_ge R Q₁ with hR | hR
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  have hRr : (Q₁ : ℝ) ≤ R := by exact_mod_cast hR
  -- the exact summation by parts identity
  have hid : ∀ n, Q₁ ≤ n → ∑ d ∈ Ioc Q₁ n, a d / d + L Q₁ / Q₁ =
      L n / n + ∑ d ∈ Ico Q₁ n, L d / ((d : ℝ) * (d + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, sum_Ico_succ_top hn]
      have hLs : L (n + 1) = L n + a (n + 1) := by
        simp only [hLdef]; rw [sum_Icc_succ_top (by omega)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hQ₁.trans hn
      rw [hLs]
      have e := ih
      push_cast
      field_simp
      field_simp at e
      nlinarith [e]
  have h1 := hid R hR
  have hLQ : 0 ≤ L Q₁ / Q₁ := div_nonneg (sum_nonneg fun d _ ↦ ha d) (by positivity)
  have h2 : L R / R ≤ α / Q₁ + β * R := by
    have hR0 : (0 : ℝ) < R := by linarith
    rw [div_le_iff₀ hR0]
    have := hL R
    have : α / Q₁ * R ≥ α := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hRr hα
    nlinarith
  have h3 : ∑ d ∈ Ico Q₁ R, L d / ((d : ℝ) * (d + 1)) ≤
      ∑ d ∈ Ico Q₁ R, (α * (1 / ((d : ℝ) * (d + 1))) + β) := by
    refine sum_le_sum fun d hd ↦ ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hQ₁.trans (mem_Ico.1 hd).1
    have hpos : (0 : ℝ) < d * (d + 1) := by positivity
    rw [div_le_iff₀ hpos, add_mul, mul_assoc, one_div, inv_mul_cancel₀ hpos.ne', mul_one]
    have := hL d
    nlinarith
  rw [sum_add_distrib, ← mul_sum, sum_Ico_inv_mul_succ hQ₁ hR, sum_const, Nat.card_Ico,
    nsmul_eq_mul] at h3
  have h4 : ((R - Q₁ : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R Q₁
  have h5 : α * (1 / Q₁ - 1 / R) ≤ α / Q₁ := by
    have : 0 ≤ α * (1 / (R : ℝ)) := by positivity
    rw [mul_sub]; linarith [show α * (1 / (Q₁ : ℝ)) = α / Q₁ by ring]
  have h6 := mul_le_mul_of_nonneg_right h4 hβ
  have e : 2 * α / Q₁ + 2 * β * R = (α / Q₁ + β * R) + (α / Q₁ + R * β) := by ring
  linarith
