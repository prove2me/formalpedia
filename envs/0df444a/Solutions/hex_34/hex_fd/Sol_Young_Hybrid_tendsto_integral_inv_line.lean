-- Prove2me | solution 1 for Young.Hybrid.tendsto_integral_inv_line
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:25:17.747191+00:00
-- url     : https://prove2.me/submissions/bc6f0f7e-a928-495c-af8c-e941dc4ac339

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Theorems.hex_17.hex_ce.Thm_Young_Hybrid_integral_inv_line
import Mathlib

/-!
# Shifting a vertical contour past a simple pole (blueprint, stage 6)

`contour_shift`: let `a < Re s₀ < b`, and let `f = G + c/(s - s₀)` off `s₀`, where `G` is
holomorphic on the closed strip `a ≤ Re s ≤ b`. If `f` is integrable on the lines `Re s = a` and
`Re s = b` and `f(σ + iT) → 0` as `|T| → ∞` uniformly in `σ ∈ [a, b]`, then
`∫ f(b + it) dt - ∫ f(a + it) dt = 2π c`, that is
`(1/2πi) ∫_{(b)} f - (1/2πi) ∫_{(a)} f = c = Res_{s₀} f`.

The proof applies Cauchy's theorem for rectangles (Mathlib) to `G` on `[a, b] × [-T, T]` and lets
`T → ∞`. The polar part is integrated by hand:
`∫_l^r du/(β + iu) = arctan(r/β) - arctan(l/β) - (i/2)(log(β² + r²) - log(β² + l²))`
(`integral_inv_line`), which tends to `π sign β` on `[-T - y₀, T - y₀]` (`tendsto_integral_inv_line`).
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid



theorem tendsto_log_ratio (β y₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (β ^ 2 + (T - y₀) ^ 2) - Real.log (β ^ 2 + (-T - y₀) ^ 2))
      atTop (𝓝 0) := by
  set φ : ℝ → ℝ := fun x ↦ (β ^ 2 * x ^ 2 + (1 - y₀ * x) ^ 2) / (β ^ 2 * x ^ 2 + (1 + y₀ * x) ^ 2)
  have hφ : ContinuousAt φ 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp
  have hφ0 : φ 0 = 1 := by simp [φ]
  have h1 : Tendsto (fun T : ℝ ↦ Real.log (φ T⁻¹)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log (by rw [hφ0]; norm_num)).comp hφ).tendsto.comp
      tendsto_inv_atTop_zero
    simpa [Function.comp_def, hφ0] using this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (|y₀| + 1)] with T hT
  have hy := le_abs_self y₀
  have hy' := neg_abs_le y₀
  have hT0 : 0 < T := by linarith [abs_nonneg y₀]
  have hA : 0 < β ^ 2 + (T - y₀) ^ 2 := by nlinarith [sq_nonneg β]
  have hB : 0 < β ^ 2 + (-T - y₀) ^ 2 := by nlinarith [sq_nonneg β]
  rw [← Real.log_div hA.ne' hB.ne']
  congr 1
  simp only [φ]
  have hT0' : T ≠ 0 := hT0.ne'
  have hTy : 0 < T + y₀ := by linarith
  have hTy' : 0 < T - y₀ := by linarith
  have e1 : 1 + y₀ * T⁻¹ = (T + y₀) / T := by field_simp
  have e2 : 1 - y₀ * T⁻¹ = (T - y₀) / T := by field_simp
  rw [e1, e2]
  field_simp
  ring











end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- `∫_{-T}^{T} dy/(β + i(y - y₀)) → π sign β`. -/
theorem solution {β : ℝ} (hβ : β ≠ 0) (y₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ y in -T..T, 1 / ((β : ℂ) + ((y - y₀ : ℝ) : ℂ) * I)) atTop
      (𝓝 (((if 0 < β then Real.pi else -Real.pi : ℝ)) : ℂ)) := by
  have heq : ∀ T : ℝ, ∫ y in -T..T, 1 / ((β : ℂ) + ((y - y₀ : ℝ) : ℂ) * I) =
      ((Real.arctan ((T - y₀) / β) - Real.arctan ((-T - y₀) / β) : ℝ) : ℂ) -
        I * (((Real.log (β ^ 2 + (T - y₀) ^ 2) - Real.log (β ^ 2 + (-T - y₀) ^ 2)) / 2 : ℝ) : ℂ) := by
    intro T
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ 1 / ((β : ℂ) + (u : ℂ) * I)) y₀,
      integral_inv_line hβ]
  simp_rw [heq]
  have harc : Tendsto (fun T : ℝ ↦ Real.arctan ((T - y₀) / β) - Real.arctan ((-T - y₀) / β))
      atTop (𝓝 (if 0 < β then Real.pi else -Real.pi)) := by
    have hA : Tendsto (fun T : ℝ ↦ T - y₀) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have hB : Tendsto (fun T : ℝ ↦ -T - y₀) atTop atBot :=
      tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
    have at1 := Real.tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds (a := Real.pi / 2))
    have at2 := Real.tendsto_arctan_atBot.mono_right (nhdsWithin_le_nhds (a := -(Real.pi / 2)))
    split_ifs with h
    · have := (at1.comp (hA.atTop_div_const h)).sub (at2.comp (hB.atBot_div_const h))
      rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at this
      exact this
    · have hn : β < 0 := lt_of_le_of_ne (not_lt.1 h) hβ
      have hB' : Tendsto (fun T : ℝ ↦ (-T - y₀) / β) atTop atTop := by
        simpa only [div_eq_mul_inv] using hB.atBot_mul_const_of_neg (inv_lt_zero.2 hn)
      have := (at2.comp (hA.atTop_div_const_of_neg hn)).sub (at1.comp hB')
      rw [show -(Real.pi / 2) - Real.pi / 2 = -Real.pi by ring] at this
      exact this
  have := ((continuous_ofReal.tendsto _).comp harc).sub
    (((continuous_ofReal.tendsto _).comp ((tendsto_log_ratio β y₀).div_const 2)).const_mul I)
  simpa using this
