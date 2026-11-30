-- Prove2me | solution 1 for FoundationsML.MultiClass.low_noise_calibration_pointwise_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:12:12.902478+00:00
-- url     : https://prove2.me/submissions/db7d16f5-1111-4460-a4f1-37263a8d0bee

import Mathlib

open Real

private theorem ZT13Aux_key (α c γ d ε : ℝ) (hα : 0 ≤ α) (hc : 0 < c) (hγ : 0 < γ) (hγd : γ ≤ d)
    (hε : 0 ≤ ε) (h : ε * (γ ^ (-α) / c) ≤ d) :
    ε ^ ((α + 2) / (α + 1)) * c ^ (-(1 / (α + 1))) ≤ d ^ 2 / (γ ^ (-α) / c) := by
  have hd : 0 < d := lt_of_lt_of_le hγ hγd
  have hα1 : 0 < α + 1 := by linarith
  set p := (α + 2) / (α + 1) with hp
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hα1.le
  have hγa : γ ^ (-α) = (γ ^ α)⁻¹ := rpow_neg hγ.le α
  have hγapos : 0 < γ ^ α := rpow_pos_of_pos hγ α
  -- ε ≤ c d γ^α
  have hε' : ε ≤ c * d * γ ^ α := by
    rw [hγa] at h
    have : ε * ((γ ^ α)⁻¹ / c) * (c * γ ^ α) = ε := by field_simp
    have h2 := mul_le_mul_of_nonneg_right h (mul_pos hc hγapos).le
    rw [this] at h2; linarith
  have h1 : ε ^ p ≤ (c * d * γ ^ α) ^ p := rpow_le_rpow hε hε' hp0
  have hsplit : (c * d * γ ^ α) ^ p = c ^ p * d ^ p * γ ^ (α * p) := by
    rw [mul_rpow (by positivity) hγapos.le, mul_rpow hc.le hd.le, ← rpow_mul hγ.le]
  -- exponents
  have hpe : p = 1 + 1 / (α + 1) := by rw [hp]; field_simp; ring
  have hαp : α * p = α + α / (α + 1) := by rw [hp]; field_simp; ring
  have hdp : p + α / (α + 1) = 2 := by rw [hp]; field_simp; ring
  have hcp : c ^ p = c * c ^ (1 / (α + 1)) := by rw [hpe, rpow_add hc, rpow_one]
  have hγp : γ ^ (α * p) = γ ^ α * γ ^ (α / (α + 1)) := by rw [hαp, rpow_add hγ]
  have hγd' : γ ^ (α / (α + 1)) ≤ d ^ (α / (α + 1)) :=
    rpow_le_rpow hγ.le hγd (div_nonneg hα hα1.le)
  have hd2 : d ^ p * d ^ (α / (α + 1)) = d ^ 2 := by
    rw [← rpow_add hd, hdp]; norm_num
  have hcinv : c ^ (-(1 / (α + 1))) * c ^ (1 / (α + 1)) = 1 := by
    rw [← rpow_add hc]; simp
  have hcpos : 0 < c ^ (1 / (α + 1)) := rpow_pos_of_pos hc _
  have hcnpos : 0 < c ^ (-(1 / (α + 1))) := rpow_pos_of_pos hc _
  -- assemble
  have key : (c * d * γ ^ α) ^ p ≤ c * c ^ (1 / (α + 1)) * d ^ 2 * γ ^ α := by
    rw [hsplit, hcp, hγp, ← hd2]
    have hdpp : 0 < d ^ p := rpow_pos_of_pos hd p
    have : c * c ^ (1 / (α + 1)) * d ^ p * (γ ^ α * γ ^ (α / (α + 1))) ≤
        c * c ^ (1 / (α + 1)) * d ^ p * (γ ^ α * d ^ (α / (α + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hγd' hγapos.le
    calc c * c ^ (1 / (α + 1)) * d ^ p * (γ ^ α * γ ^ (α / (α + 1)))
        ≤ c * c ^ (1 / (α + 1)) * d ^ p * (γ ^ α * d ^ (α / (α + 1))) := this
      _ = c * c ^ (1 / (α + 1)) * (d ^ p * d ^ (α / (α + 1))) * γ ^ α := by ring
  have hR : d ^ 2 / (γ ^ (-α) / c) = c * d ^ 2 * γ ^ α := by
    rw [hγa]; field_simp
  rw [hR]
  calc ε ^ p * c ^ (-(1 / (α + 1)))
      ≤ (c * c ^ (1 / (α + 1)) * d ^ 2 * γ ^ α) * c ^ (-(1 / (α + 1))) :=
        mul_le_mul_of_nonneg_right (h1.trans key) hcnpos.le
    _ = c * d ^ 2 * γ ^ α * (c ^ (-(1 / (α + 1))) * c ^ (1 / (α + 1))) := by ring
    _ = c * d ^ 2 * γ ^ α := by rw [hcinv, mul_one]

theorem solution (α cγ cφ γ d ε ΔW : ℝ) (hα : 0 ≤ α) (hcγ : 0 < cγ) (hcφ : 0 < cφ)
    (hγ : 0 < γ) (hγd : γ ≤ d) (hε : 0 ≤ ε) (hW : d ^ 2 / cφ ^ 2 ≤ ΔW)
    (h : ε * (γ ^ (-α) / cγ) ≤ d) :
    ε ^ ((α + 2) / (α + 1)) * cγ ^ (-(1 / (α + 1))) / cφ ^ 2 ≤ ΔW / (γ ^ (-α) / cγ) := by
  have hk := ZT13Aux_key α cγ γ d ε hα hcγ hγ hγd hε h
  have hv : 0 < γ ^ (-α) / cγ := div_pos (Real.rpow_pos_of_pos hγ _) hcγ
  have hcφ2 : 0 < cφ ^ 2 := by positivity
  calc ε ^ ((α + 2) / (α + 1)) * cγ ^ (-(1 / (α + 1))) / cφ ^ 2
      ≤ d ^ 2 / (γ ^ (-α) / cγ) / cφ ^ 2 := div_le_div_of_nonneg_right hk hcφ2.le
    _ = (d ^ 2 / cφ ^ 2) / (γ ^ (-α) / cγ) := by ring
    _ ≤ ΔW / (γ ^ (-α) / cγ) := div_le_div_of_nonneg_right hW hv.le
