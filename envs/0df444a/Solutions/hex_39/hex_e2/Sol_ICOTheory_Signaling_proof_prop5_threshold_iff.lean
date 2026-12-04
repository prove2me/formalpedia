-- Prove2me | solution 1 for ICOTheory.Signaling.proof_prop5_threshold_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:40:53.545212+00:00
-- url     : https://prove2.me/submissions/3e94455a-ac28-4e8e-865d-71153be78386

import Mathlib
import Definitions.hex_4f.hex_53.Def_ICOTheory_Signaling_alphaStar

open ICOTheory.Signaling in
theorem solution {μH μL σ γ : ℝ} (hμ : μL < μH) (hσ : 0 < σ) (hγ : 0 < γ)
    {t : ℝ} (ht : t ≤ 1) :
    (1 / 4) * μL ≥ t * (1 / 4) * μH + (1 - t) * (1 / 4) * μL - (1 / 32) * γ * (1 - t) ^ 2 * σ ^ 2
      ↔ t ≤ alphaStar μH μL σ γ := by
  have hk : 0 < σ ^ 2 * γ := by positivity
  have hD : 0 < 4 * μH - 4 * μL := by linarith
  have hP : 0 ≤ (4 * μH - 4 * μL) * (4 * μH - 4 * μL + 2 * σ ^ 2 * γ) := by positivity
  have hr0 := Real.sqrt_nonneg ((4 * μH - 4 * μL) * (4 * μH - 4 * μL + 2 * σ ^ 2 * γ))
  have hr2 := Real.sq_sqrt hP
  unfold alphaStar
  rw [le_div_iff₀ hk]
  generalize Real.sqrt ((4 * μH - 4 * μL) * (4 * μH - 4 * μL + 2 * σ ^ 2 * γ)) = r at hr0 hr2 ⊢
  have key : (1 / 4) * μL ≥ t * (1 / 4) * μH + (1 - t) * (1 / 4) * μL
      - (1 / 32) * γ * (1 - t) ^ 2 * σ ^ 2 ↔
      2 * (4 * μH - 4 * μL) * t ≤ σ ^ 2 * γ * (1 - t) ^ 2 := by
    constructor <;> intro h <;> nlinarith
  rw [key]
  replace hr2 : r ^ 2 = (4 * μH - 4 * μL) * (4 * μH - 4 * μL + 2 * (σ ^ 2 * γ)) := by
    rw [hr2]; ring
  generalize σ ^ 2 * γ = k at hk hr2 ⊢
  generalize 4 * μH - 4 * μL = D at hD hr2 ⊢
  have hX : 0 < k * (1 - t) + D := by nlinarith
  have hdiff : (k * (1 - t) + D) ^ 2 - r ^ 2 = k * (k * (1 - t) ^ 2 - 2 * D * t) := by
    rw [hr2]; ring
  constructor
  · intro h
    have h2 : 0 ≤ k * (k * (1 - t) ^ 2 - 2 * D * t) := mul_nonneg hk.le (by linarith)
    have : r ≤ k * (1 - t) + D := (pow_le_pow_iff_left₀ hr0 hX.le two_ne_zero).1 (by linarith)
    nlinarith
  · intro h
    have h1 : r ≤ k * (1 - t) + D := by linarith
    have : r ^ 2 ≤ (k * (1 - t) + D) ^ 2 := pow_le_pow_left₀ hr0 h1 2
    have h3 : 0 ≤ k * (k * (1 - t) ^ 2 - 2 * D * t) := by linarith
    have := (mul_nonneg_iff_of_pos_left hk).1 h3
    linarith
