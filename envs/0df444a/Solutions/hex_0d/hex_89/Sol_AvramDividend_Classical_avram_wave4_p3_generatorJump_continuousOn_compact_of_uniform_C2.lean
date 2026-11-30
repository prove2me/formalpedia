-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave4_p3_generatorJump_continuousOn_compact_of_uniform_C2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-31T11:47:43.4079+00:00
-- url     : https://prove2.me/submissions/345a3819-34a4-4a0c-855b-fe397ab60a6c

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_c9.hex_a1.Thm_AvramDividend_Classical_avram_wave4_p3_generator_integrand_uniform_monotone_C2_quadratic_bound
import Theorems.hex_00.hex_41.Thm_AvramDividend_Classical_continuousWithinAt_integral_of_integrable_uniform_bound

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Uniform C² Lévy domination gives compact-state continuity of the compensated jump term. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ)
    (hnonneg : ∀ z : ℝ, 0 ≤ f z) (hmono : Monotone f)
    (a l u : ℝ) (hl : 0 < l) (hlu : l < u) (hu : u < a)
    (hC2 : ContDiffOn ℝ 2 f (Ioo 0 a))
    (hjump : ∀ x ∈ Icc l u,
      ∀ᵐ y ∂(X.ν.restrict (Iio 0)),
        ContinuousWithinAt
          (fun z : ℝ => SpectrallyNegativeLevy.generatorIntegrand f z y)
          (Icc l u) x) :
    ContinuousOn
      (fun x : ℝ =>
        ∫ y : ℝ, SpectrallyNegativeLevy.generatorIntegrand f x y
          ∂(X.ν.restrict (Iio 0)))
      (Icc l u) := by
  let μ : Measure ℝ := X.ν.restrict (Iio 0)
  obtain ⟨C, hC, hCb⟩ :=
    avram_wave4_p3_generator_integrand_uniform_monotone_C2_quadratic_bound
      X f hnonneg hmono a l u hl hlu hu hC2
  have hmin_meas :
      AEStronglyMeasurable (fun y : ℝ => min 1 (y ^ 2)) X.ν := by
    fun_prop
  have hmin_nonneg :
      0 ≤ᵐ[X.ν] (fun y : ℝ => min 1 (y ^ 2)) := by
    filter_upwards with y
    positivity
  have hmin_full :
      Integrable (fun y : ℝ => min 1 (y ^ 2)) X.ν :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hmin_meas hmin_nonneg).mp (ne_of_lt X.ν_integrable)
  have hmin : Integrable (fun y : ℝ => min 1 (y ^ 2)) μ :=
    hmin_full.mono_measure Measure.restrict_le_self
  have hbound_int :
      Integrable (fun y : ℝ => C * min 1 (y ^ 2)) μ :=
    hmin.const_mul C
  have hmeas : ∀ x ∈ Icc l u,
      AEStronglyMeasurable
        (SpectrallyNegativeLevy.generatorIntegrand f x) μ := by
    intro x hx
    have hshift : Measurable (fun y : ℝ => f (x + y)) :=
      hmono.measurable.comp (measurable_const.add measurable_id)
    have hind :
        Measurable
          (fun y : ℝ =>
            (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) :=
      measurable_const.indicator measurableSet_Ioo
    have hmeas :
        Measurable (SpectrallyNegativeLevy.generatorIntegrand f x) := by
      unfold SpectrallyNegativeLevy.generatorIntegrand
      exact (hshift.sub measurable_const).sub
        ((measurable_const.mul measurable_id).mul hind)
    exact hmeas.aestronglyMeasurable
  have hbound : ∀ x ∈ Icc l u,
      ∀ᵐ y ∂μ, ‖SpectrallyNegativeLevy.generatorIntegrand f x y‖ ≤
        C * min 1 (y ^ 2) := by
    intro x hx
    filter_upwards [MeasureTheory.self_mem_ae_restrict
      (μ := X.ν) measurableSet_Iio] with y hy
    exact hCb x hx y hy
  intro x hx
  exact continuousWithinAt_integral_of_integrable_uniform_bound
    μ (Icc l u)
    (fun z y => SpectrallyNegativeLevy.generatorIntegrand f z y)
    (fun y => C * min 1 (y ^ 2)) x hx
    hmeas hbound hbound_int (hjump x hx)
