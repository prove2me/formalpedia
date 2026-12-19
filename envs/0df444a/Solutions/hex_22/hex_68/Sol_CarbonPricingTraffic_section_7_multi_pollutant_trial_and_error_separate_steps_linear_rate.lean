-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:30:08.225718+00:00
-- url     : https://prove2.me/submissions/3c6e087b-d917-4c47-899c-e222ec26e91e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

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
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤ (1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set C := ∑ j, w j * ∑ ip, g j ip ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / w j with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k =>
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the equilibrium price is a fixed point of the weighted projected update
  have hfix : ∀ j, ls j = max 0 (ls j + α * w j * (Gt j xstar - B j)) := by
    intro j
    rcases eq_or_lt_of_le (hls j) with h | h
    · rw [← h, zero_add]
      have : α * w j * (Gt j xstar - B j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hw j).le)
          (by have := hB j; simp only [hGt]; linarith)
      exact (max_eq_left this).symm
    · have hz : B j - Gt j xstar = 0 := by
        have := hcs j
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · simpa [hGt] using h'
      have : Gt j xstar - B j = 0 := by linarith
      rw [this, mul_zero, add_zero, max_eq_right (hls j)]
  -- weighted Cauchy–Schwarz estimates
  have hCS : ∀ d : J → ℝ, ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ (∑ j, d j ^ 2 / w j) * C := by
    intro d
    have hpt : ∀ ip, (∑ j, d j * g j ip) ^ 2 ≤
        (∑ j, d j ^ 2 / w j) * ∑ j, w j * g j ip ^ 2 := by
      intro ip
      have e : ∑ j, d j * g j ip = ∑ j, (d j / Real.sqrt (w j)) * (Real.sqrt (w j) * g j ip) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
        field_simp
      have e1 : ∀ j, (d j / Real.sqrt (w j)) ^ 2 = d j ^ 2 / w j := fun j => by
        rw [div_pow, Real.sq_sqrt (hw j).le]
      have e2 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 := fun j => by
        rw [mul_pow, Real.sq_sqrt (hw j).le]
      rw [e]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => d j / Real.sqrt (w j))
        (fun j => Real.sqrt (w j) * g j ip)
      simp only [e1, e2] at this
      exact this
    calc ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ ∑ ip, ((∑ j, d j ^ 2 / w j) * ∑ j, w j * g j ip ^ 2) :=
          Finset.sum_le_sum fun ip _ => hpt ip
      _ = (∑ j, d j ^ 2 / w j) * ∑ ip, ∑ j, w j * g j ip ^ 2 := by rw [Finset.mul_sum]
      _ = (∑ j, d j ^ 2 / w j) * C := by
          rw [hC, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have hGdiff : ∀ k, ∑ j, w j * (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ C * E k := by
    intro k
    have hj : ∀ j, w j * (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤
        w j * (∑ ip, g j ip ^ 2) * E k := by
      intro j
      have hd : Gt j (xs (lam k)) - Gt j xstar = ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
        simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      rw [hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (hw j).le
    calc ∑ j, w j * (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ ∑ j, w j * (∑ ip, g j ip ^ 2) * E k :=
          Finset.sum_le_sum fun j _ => hj j
      _ = C * E k := by rw [← Finset.sum_mul]
  have hEb : ∀ k, μ ^ 2 * E k ≤ D k * C := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar (xs (lam k))
      hxstar (hxs _ (hnn k))).2
    have h2 := hCS (fun j => lam k j - ls j)
    change μ ^ 2 * E k ≤ _ at h
    linarith
  -- one step
  have one : ∀ k, D (k + 1) ≤ (1 - α * κ) * D k := by
    intro k
    have hj : ∀ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤
        (lam k j - ls j + α * w j * (Gt j (xs (lam k)) - Gt j xstar)) ^ 2 / w j := by
      intro j
      refine div_le_div_of_nonneg_right ?_ (hw j).le
      rw [hstep k j]
      conv_lhs => rw [hfix j]
      have h := abs_max_sub_max_le_abs (lam k j + α * w j * (Gt j (xs (lam k)) - B j))
        (ls j + α * w j * (Gt j xstar - B j)) 0
      rw [max_comm (lam k j + _) 0, max_comm (ls j + _) 0] at h
      have heq : lam k j + α * w j * (Gt j (xs (lam k)) - B j) -
          (ls j + α * w j * (Gt j xstar - B j)) =
          lam k j - ls j + α * w j * (Gt j (xs (lam k)) - Gt j xstar) := by ring
      rw [heq] at h
      rw [← sq_abs, ← sq_abs (lam k j - ls j + _)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hexp : ∑ j, (lam k j - ls j + α * w j * (Gt j (xs (lam k)) - Gt j xstar)) ^ 2 / w j =
        D k + 2 * α * ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) +
          α ^ 2 * ∑ j, w j * (Gt j (xs (lam k)) - Gt j xstar) ^ 2 := by
      simp only [hD, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hwj : w j ≠ 0 := (hw j).ne'
      field_simp
      ring
    have h1 : D (k + 1) ≤ D k + 2 * α * ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) +
        α ^ 2 * ∑ j, w j * (Gt j (xs (lam k)) - Gt j xstar) ^ 2 :=
      (Finset.sum_le_sum fun j _ => hj j).trans hexp.le
    have h2 : ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) ≤ -(κ * D k) :=
      hκ (lam k) (hnn k)
    have h3 : α ^ 2 * ∑ j, w j * (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ α * κ * D k := by
      have e1 := mul_le_mul_of_nonneg_left (hGdiff k) (sq_nonneg α)
      have e2 : μ ^ 2 * (α ^ 2 * (C * E k)) ≤ μ ^ 2 * (α * κ * D k) := by
        have hE := hEb k
        have q1 : μ ^ 2 * (α ^ 2 * (C * E k)) = α ^ 2 * C * (μ ^ 2 * E k) := by ring
        have q2 : α ^ 2 * C * (μ ^ 2 * E k) ≤ α ^ 2 * C * (D k * C) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg α) hC0)
        have q3 : α ^ 2 * C * (D k * C) = α * D k * (α * C ^ 2) := by ring
        have q4 : α * D k * (α * C ^ 2) ≤ α * D k * (κ * μ ^ 2) :=
          mul_le_mul_of_nonneg_left hαC (mul_nonneg hα.le (hD0 k))
        have q5 : α * D k * (κ * μ ^ 2) = μ ^ 2 * (α * κ * D k) := by ring
        linarith
      have e3 : α ^ 2 * (C * E k) ≤ α * κ * D k := le_of_mul_le_mul_left e2 (pow_pos hμ 2)
      linarith
    have h4 : 2 * α * ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) ≤
        2 * α * (-(κ * D k)) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : (1 - α * κ) * D k = D k + 2 * α * (-(κ * D k)) + α * κ * D k := by ring
    rw [e]
    linarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := one n
    have hc : 0 ≤ 1 - α * κ := by linarith
    calc D (n + 1) ≤ (1 - α * κ) * D n := h
      _ ≤ (1 - α * κ) * ((1 - α * κ) ^ n * D 0) := mul_le_mul_of_nonneg_left ih hc
      _ = (1 - α * κ) ^ (n + 1) * D 0 := by ring
