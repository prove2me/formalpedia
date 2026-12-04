-- Prove2me | solution 1 for Mandelbrot.exists_analytic_sqrt_of_isSimplyConnected
-- status  : ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-12-04T21:17:39.576486+00:00
-- url     : https://prove2.me/submissions/d6149e80-ad36-4f87-8d7d-845f25b1d23c

import Mathlib

open Set Filter
open scoped Topology

theorem solution {U : Set ℂ} (hUo : IsOpen U)
    (hUsc : IsSimplyConnected U) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z ∈ U, g z ^ 2 = f z := by
  classical
  have hfc : ContinuousOn f U := hf.continuousOn
  obtain ⟨b, hbc, hb⟩ := Complex.exists_continuousOn_pow_eq hUsc hUo hfc
    (by
      intro hmem
      simp only [Set.mem_image] at hmem
      obtain ⟨z, hz, hz0⟩ := hmem
      exact hf0 z hz hz0) (n := 2) two_ne_zero
  refine ⟨b, ?_, fun z hz => hb z⟩
  -- `b` never vanishes on `U`
  have hbne : ∀ z ∈ U, b z ≠ 0 := by
    intro z hz h0
    have h2 := hb z
    rw [h0, zero_pow two_ne_zero] at h2
    exact hf0 z hz h2.symm
  -- upgrade to analyticity via differentiability on the open set `U`
  rw [Complex.analyticOnNhd_iff_differentiableOn hUo]
  intro z₀ hz₀
  have hbc₀ : ContinuousAt b z₀ := hbc.continuousAt (hUo.mem_nhds hz₀)
  have hbf₀ : DifferentiableAt ℂ f z₀ := (hf z₀ hz₀).differentiableAt
  have hbn0 : b z₀ ≠ 0 := hbne z₀ hz₀
  -- `b z + b z₀ → 2 * b z₀` along `𝓝[≠] z₀`
  have hsum : Tendsto (fun z => b z + b z₀) (𝓝[≠] z₀) (𝓝 (2 * b z₀)) := by
    have h1 : Tendsto (fun z => b z + b z₀) (𝓝 z₀) (𝓝 (b z₀ + b z₀)) :=
      (hbc₀.tendsto).add tendsto_const_nhds
    have h2 : Tendsto (fun z => b z + b z₀) (𝓝[≠] z₀) (𝓝 (b z₀ + b z₀)) :=
      Filter.Tendsto.mono_left h1 nhdsWithin_le_nhds
    simpa [two_mul] using h2
  have hne0 : 2 * b z₀ ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (by norm_num)
    · exact hbn0 h1
  have hb0pos : (0:ℝ) < ‖b z₀‖ := by positivity
  -- eventually `b z + b z₀ ≠ 0`
  have hev : ∀ᶠ z in 𝓝[≠] z₀, b z + b z₀ ≠ 0 := by
    have h := hsum.eventually (Metric.ball_mem_nhds (2 * b z₀) hb0pos)
    filter_upwards [h] with z hz h0
    simp only [dist_eq_norm] at hz
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_two] at hz
    linarith
  -- slope of `f` tends to `deriv f z₀`
  have hslopef : Tendsto (slope f z₀) (𝓝[≠] z₀) (𝓝 (deriv f z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hbf₀.hasDerivAt
  -- therefore the slope of `b` tends to `deriv f z₀ / (2 * b z₀)`
  have hEq : slope b z₀ =ᶠ[𝓝[≠] z₀] (fun z => slope f z₀ z / (b z + b z₀)) := by
    filter_upwards [hev] with z hne
    have hbz2 : b z + b z₀ ≠ 0 := hne
    have hsl : slope b z₀ z = (b z - b z₀) / (z - z₀) := slope_def_field b z₀ z
    have hsf : slope f z₀ z = (f z - f z₀) / (z - z₀) := slope_def_field f z₀ z
    have h1 : (b z + b z₀) * (b z - b z₀) = f z - f z₀ := by
      rw [← sq_sub_sq, hb z, hb z₀]
    rcases eq_or_ne z z₀ with rfl | hzne
    · simp
    · rw [hsl, hsf]
      field_simp [hbz2, sub_ne_zero.mpr hzne]
      rw [mul_comm (b z - b z₀)]
      exact h1
  have hinv : Tendsto (fun z => (b z + b z₀)⁻¹) (𝓝[≠] z₀) (𝓝 ((2 * b z₀)⁻¹)) :=
    (tendsto_inv_iff₀ hne0).mpr hsum
  have hlim : Tendsto (fun z => slope f z₀ z / (b z + b z₀)) (𝓝[≠] z₀)
      (𝓝 (deriv f z₀ / (2 * b z₀))) :=
    hslopef.mul hinv
  have hkey : Tendsto (slope b z₀) (𝓝[≠] z₀) (𝓝 (deriv f z₀ / (2 * b z₀))) :=
    Filter.Tendsto.congr' hEq.symm hlim
  have hda : DifferentiableAt ℂ b z₀ :=
    (hasDerivAt_iff_tendsto_slope.mpr hkey).differentiableAt
  exact hda.differentiableWithinAt
