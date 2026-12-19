-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_eventual_noise_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:46:29.424327+00:00
-- url     : https://prove2.me/submissions/4065360f-3500-428a-b825-7a83fc63e9ff

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_58.hex_02.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_eventual_neighbourhood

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
    (V : ℝ) (hV : ∀ η : ℝ, 0 < η → ∀ᶠ k in Filter.atTop,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V + η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      α * V / (1 - Real.sqrt (1 - α * κ)) + ε := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  have hq1 : Real.sqrt (1 - α * κ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hq : 0 < 1 - Real.sqrt (1 - α * κ) := by linarith
  intro ε hε
  set q := Real.sqrt (1 - α * κ) with hqdef
  have hη : 0 < ε * (1 - q) / (2 * α) := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hV _ hη)
  have key :=
    section_7_multi_pollutant_trial_and_error_noisy_separate_steps_eventual_neighbourhood N τ μ hμ
      hsm g B w hw xs hxs ls hls xstar hxstar hB hcs κ hκ α hα hκ0 hακ hαC
      (fun i => lam (i + K)) (fun j => hnn (0 + K) j) (fun i => obs (i + K))
      (fun i j => by
        show lam (i + 1 + K) j = _
        rw [show i + 1 + K = (i + K) + 1 by omega]
        exact hstep _ _)
      (V + ε * (1 - q) / (2 * α)) (fun i => hK (i + K) (by omega))
      (ε / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := key
  rw [Filter.eventually_atTop]
  refine ⟨N0 + K, fun n hn => ?_⟩
  have h1 := hN0 (n - K) (by omega)
  rw [show n - K + K = n by omega] at h1
  have h2 : α * (V + ε * (1 - q) / (2 * α)) / (1 - q) = α * V / (1 - q) + ε / 2 := by
    field_simp
  rw [h2] at h1
  linarith
