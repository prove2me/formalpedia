-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceBVExponentSlopeAtInfinityV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T08:51:15.378872+00:00
-- url     : https://prove2.me/submissions/c73354a7-51ef-4371-ad2b-6fb97422bd55

import Mathlib

open MeasureTheory Filter Set Topology
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem solution (μ : Measure ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (hone : ψ 1 < d)
    (hψ : ∀ θ ≥ 0,
      ψ θ = d * θ - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) ∂μ) :
    Tendsto (fun θ => ψ θ / θ) atTop (𝓝 d) := by
  -- The unit-time jump kernel.
  have hF1 : 0 < ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y)) ∂μ := by
    have h1 := hψ 1 (by norm_num)
    have h2 : (∫ y in Ioi (0 : ℝ), (1 - Real.exp (-(1 : ℝ) * y)) ∂μ)
        = ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y)) ∂μ := by
      simp only [neg_one_mul]
    rw [h2] at h1
    linarith
  -- Strict inequality at `θ = 1` forces the kernel to be integrable.
  have hg_int : Integrable (fun y : ℝ => 1 - Real.exp (-y))
      (μ.restrict (Ioi (0 : ℝ))) := by
    by_contra h
    have h0 : ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-y)) ∂μ = 0 := integral_undef h
    linarith
  -- Domination of the scaled kernel, eventually in `θ`.
  have hbound : ∀ᶠ θ in atTop, ∀ᵐ y ∂(μ.restrict (Ioi (0 : ℝ))),
      ‖(1 - Real.exp (-θ * y)) / θ‖ ≤ 1 - Real.exp (-y) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
    have hkey : 1 - Real.exp (-θ * y) ≤ θ * (1 - Real.exp (-y)) := by
      -- Bernoulli's inequality for real exponents.
      have hs : -1 ≤ Real.exp (-y) - 1 := by
        have := Real.exp_pos (-y)
        linarith
      have hbern := one_add_mul_self_le_rpow_one_add hs hθ
      rw [show 1 + (Real.exp (-y) - 1) = Real.exp (-y) by ring] at hbern
      have hexp_rpow : Real.exp (-y) ^ θ = Real.exp (-θ * y) := by
        rw [← Real.exp_mul]
        congr 1
        ring
      rw [hexp_rpow] at hbern
      nlinarith
    have hexp_nonneg : 0 ≤ 1 - Real.exp (-θ * y) := by
      have : Real.exp (-θ * y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hθ0 hy0]
      linarith
    have hq : 0 ≤ (1 - Real.exp (-θ * y)) / θ := div_nonneg hexp_nonneg hθ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hq, div_le_iff₀ hθ0]
    linarith
  -- Pointwise convergence of the scaled kernel to zero.
  have hlim : ∀ᵐ y ∂(μ.restrict (Ioi (0 : ℝ))),
      Tendsto (fun θ : ℝ => (1 - Real.exp (-θ * y)) / θ) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hneg : Tendsto (fun θ : ℝ => -θ * y) atTop atBot := by
      have h : Tendsto (fun θ : ℝ => θ * y) atTop atTop :=
        tendsto_id.atTop_mul_const hy0
      have hcomp : Tendsto (fun θ : ℝ => -(θ * y)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h
      simpa only [neg_mul] using hcomp
    have hexp : Tendsto (fun θ : ℝ => Real.exp (-θ * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have h1 : Tendsto (fun θ : ℝ => 1 - Real.exp (-θ * y)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexp
    simpa using h1.div_atTop tendsto_id
  -- Measurability of the scaled kernel.
  have hmeas : ∀ᶠ θ in atTop,
      AEStronglyMeasurable (fun y : ℝ => (1 - Real.exp (-θ * y)) / θ)
        (μ.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with θ
    exact (by fun_prop : Measurable fun y : ℝ => (1 - Real.exp (-θ * y)) / θ).aestronglyMeasurable
  -- Dominated convergence: the scaled integral vanishes at infinity.
  have hInt : Tendsto
      (fun θ : ℝ => ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) / θ ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := μ.restrict (Ioi (0 : ℝ))) (l := atTop)
      (F := fun θ y => (1 - Real.exp (-θ * y)) / θ)
      (f := fun _ => (0 : ℝ)) (fun y : ℝ => 1 - Real.exp (-y))
      hmeas hbound hg_int hlim
    simpa using h
  -- Rewrite `ψ θ / θ` as `d` minus the scaled integral.
  have hψdiv : ∀ᶠ θ in atTop,
      ψ θ / θ = d - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) / θ ∂μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    rw [hψ θ hθ.le, integral_div]
    field_simp
  have hd : Tendsto
      (fun θ : ℝ => d - ∫ y in Ioi (0 : ℝ), (1 - Real.exp (-θ * y)) / θ ∂μ)
      atTop (𝓝 (d - 0)) := tendsto_const_nhds.sub hInt
  have hfin := hd.congr' (hψdiv.mono fun θ h => h.symm)
  simpa using hfin
