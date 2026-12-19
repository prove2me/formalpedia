-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_iteration_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:53:45.038747+00:00
-- url     : https://prove2.me/submissions/a47c5bd6-6d1a-486b-b3a1-8f026a4c337b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_22.hex_68.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤ Real.exp (-(α * κ * n)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j) ∧
    (∀ ε > 0, ∀ n : ℕ, Real.log ((∑ j, (lam 0 j - ls j) ^ 2 / w j) / ε) ≤ α * κ * n →
      ∑ j, (lam n j - ls j) ^ 2 / w j ≤ ε) := by
  have main : ∀ n : ℕ, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      Real.exp (-(α * κ * n)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
    intro n
    have h := section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate N τ μ hμ hsm g B
      w hw xs hxs ls hls xstar hxstar hB hcs κ hκ α hα hακ hαC lam h0 hstep n
    have hD0 : 0 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / w j := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
    have hc : 0 ≤ 1 - α * κ := by linarith
    have hle : 1 - α * κ ≤ Real.exp (-(α * κ)) := by
      have := Real.add_one_le_exp (-(α * κ)); linarith
    have hpow : (1 - α * κ) ^ n ≤ Real.exp (-(α * κ * n)) := by
      calc (1 - α * κ) ^ n ≤ Real.exp (-(α * κ)) ^ n := pow_le_pow_left₀ hc hle n
        _ = Real.exp (-(α * κ * n)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc ∑ j, (lam n j - ls j) ^ 2 / w j ≤ (1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := h
      _ ≤ Real.exp (-(α * κ * n)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j :=
          mul_le_mul_of_nonneg_right hpow hD0
  refine ⟨main, fun ε hε n hn => ?_⟩
  set D0 := ∑ j, (lam 0 j - ls j) ^ 2 / w j with hD0def
  have hD0 : 0 ≤ D0 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hm := main n
  rcases eq_or_lt_of_le hD0 with h0' | hpos
  · rw [← h0', mul_zero] at hm; linarith
  · have hexp : Real.exp (-(α * κ * n)) ≤ ε / D0 := by
      have h1 : Real.exp (-(α * κ * n)) ≤ Real.exp (-Real.log (D0 / ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hpos hε), inv_div] at h1
      exact h1
    calc ∑ j, (lam n j - ls j) ^ 2 / w j ≤ Real.exp (-(α * κ * n)) * D0 := hm
      _ ≤ ε / D0 * D0 := mul_le_mul_of_nonneg_right hexp hD0
      _ = ε := div_mul_cancel₀ ε hpos.ne'
