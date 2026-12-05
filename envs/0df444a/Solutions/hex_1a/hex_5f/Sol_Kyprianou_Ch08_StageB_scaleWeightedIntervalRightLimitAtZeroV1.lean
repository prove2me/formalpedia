-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.scaleWeightedIntervalRightLimitAtZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:34.780501+00:00
-- url     : https://prove2.me/submissions/a9632d80-73f2-4001-9fd7-f28feceb7570

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped Topology
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hW : HasSourceScaleFamily ψ W) (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) :
    Tendsto (fun p : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W 0 y)) := by
  have hP : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ p := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (show (0 : ℝ) < p from hp).le
  have hPoint (y : ℝ) (hy : 0 ≤ y) :
      Tendsto (fun p : ℝ => W p y) (𝓝[>] (0 : ℝ)) (𝓝 (W 0 y)) := by
    obtain ⟨F, hF, hEq⟩ := source_result8_3_v2 ψ W hW y hy
    have hContinuous : Continuous (fun p : ℝ => (F (p : ℂ)).re) :=
      Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal)
    have hT := hContinuous.continuousAt (x := (0 : ℝ))
    have hZero : (F (0 : ℂ)).re = W 0 y := by
      have he := hEq 0 le_rfl
      simpa using congrArg Complex.re he
    have hTi : Tendsto (fun p : ℝ => (F (p : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 (W 0 y)) := by
      convert hT.tendsto.mono_left nhdsWithin_le_nhds using 1
      simp [hZero]
    apply hTi.congr'
    filter_upwards [hP] with p hp
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hEq p hp)
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  have hμ : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact (measure_Ioc_lt_top (μ := volume))⟩
  simp_rw [intervalIntegral.integral_of_le hx.le]
  change Tendsto (fun p : ℝ => ∫ y, Real.exp (-c*y)*W p y ∂μ)
    (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, Real.exp (-c*y)*W 0 y ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun p y => Real.exp (-c*y)*W p y) (f := fun y => Real.exp (-c*y)*W 0 y)
    (fun _ => W 0 x + 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hP] with p hp
    have H : ContinuousOn (fun y : ℝ => Real.exp (-c*y)*W p y) (Ioc 0 x) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((hW p hp).2.2.2.1).mono (fun _ h => h.1.le))
    exact (H.aemeasurable measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [hP, (hPoint x hx.le).eventually (Iio_mem_nhds
      (lt_add_of_pos_right (W 0 x) zero_lt_one))] with p hp hpx
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
    have hWy : 0 ≤ W p y := (hW p hp).2.2.1 y
    have hExp : Real.exp (-c*y) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hy.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hWy)]
    calc
      Real.exp (-c*y)*W p y ≤ 1*W p y := mul_le_mul_of_nonneg_right hExp hWy
      _ = W p y := one_mul _
      _ ≤ W p x := (hW p hp).2.2.2.2.1 hy.1.le hx.le hy.2
      _ ≤ W 0 x+1 := hpx.le
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
    exact (hPoint y hy.1.le).const_mul (Real.exp (-c*y))
