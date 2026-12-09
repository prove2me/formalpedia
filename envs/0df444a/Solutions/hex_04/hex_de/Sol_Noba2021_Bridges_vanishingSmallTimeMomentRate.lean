-- Prove2me | solution 1 for Noba2021.Bridges.vanishingSmallTimeMomentRate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:33:55.035964+00:00
-- url     : https://prove2.me/submissions/2e84bb27-dd9d-40c9-9cc5-b32c734ec048

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (C : ℝ) :
    Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C*(t:ℝ))
      (𝓝 0) (𝓝 0) := by
  have H (t : ℝ≥0) : (Real.sqrt (t:ℝ))⁻¹*(t:ℝ)=Real.sqrt (t:ℝ) := by
    by_cases h : t=0
    · simp [h]
    · have hp : 0 < (t:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr h
      rw [← Real.sq_sqrt hp.le]
      have hR : Real.sqrt (Real.sqrt (t:ℝ)^2)=Real.sqrt (t:ℝ) := Real.sqrt_sq (Real.sqrt_nonneg _)
      rw [hR]
      field_simp [Real.sqrt_ne_zero'.mpr hp] <;> ring
  have Heq : (fun t : ℝ≥0 => Real.sqrt (t:ℝ)+(1+(Real.sqrt (t:ℝ))⁻¹)*C*(t:ℝ)) =
      fun t : ℝ≥0 => Real.sqrt (t:ℝ)+C*((t:ℝ)+Real.sqrt (t:ℝ)) := by
    funext t
    calc
      _ = Real.sqrt (t:ℝ)+C*((t:ℝ)+(Real.sqrt (t:ℝ))⁻¹*(t:ℝ)) := by ring
      _ = _ := by rw [H]
  rw [Heq]
  have hT : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt
  have hs : Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hT
  simpa only [add_zero,mul_zero] using hs.add ((hT.add hs).const_mul C)
