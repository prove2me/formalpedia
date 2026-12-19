-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_cap_violation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:06:49.717993+00:00
-- url     : https://prove2.me/submissions/a31783bc-3fdf-4717-865e-4c0849bc3fd8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_55.hex_8b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_flow_bound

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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n j, μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ))) := by
  intro n j
  have hflow := section_7_multi_pollutant_trial_and_error_noisy_separate_steps_flow_bound N τ μ hμ hsm
    g B w hw xs hxs ls hls xstar hxstar hB hcs κ hκ α hα hκ0 hακ hαC lam h0 obs hstep V hV n
  set R := Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
    α * V / (1 - Real.sqrt (1 - α * κ)) with hR
  set e := Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) with he
  have hd : Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar = ∑ ip, g j ip * (xs (lam n) ip - xstar ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hcs1 : ∑ ip, g j ip * (xs (lam n) ip - xstar ip) ≤ Real.sqrt (∑ ip, g j ip ^ 2) * e :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hB' := hB j
  have h1 : Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * e := by linarith
  have h2 : μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) ≤
      μ * (Real.sqrt (∑ ip, g j ip ^ 2) * e) := mul_le_mul_of_nonneg_left h1 hμ.le
  have h3 : Real.sqrt (∑ ip, g j ip ^ 2) * (μ * e) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * R) :=
    mul_le_mul_of_nonneg_left hflow (Real.sqrt_nonneg _)
  have q1 : μ * (Real.sqrt (∑ ip, g j ip ^ 2) * e) = Real.sqrt (∑ ip, g j ip ^ 2) * (μ * e) := by ring
  have q2 : Real.sqrt (∑ ip, g j ip ^ 2) * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * R) =
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * R := by ring
  linarith
