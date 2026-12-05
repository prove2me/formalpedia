-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.descendingRenewalMeasureFiniteLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:38:19.958969+00:00
-- url     : https://prove2.me/submissions/907523c1-ede1-4aa9-b1b3-e40f2e8b80ac

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem solution (jump : Measure ℝ) (d : ℝ) (hd : 0 < d)
    (hK : IntegrableOn (descendingJumpTail jump) (Ioi 0) volume)
    (hgap : d⁻¹ * (∫ y in Ioi (0 : ℝ), descendingJumpTail jump y) < 1) :
    let ν := descendingRenewalMeasure jump d
    ν (Iio 0) = 0 ∧ ν ≪ (volume : Measure ℝ) ∧ ν univ < 1 ∧
    ∀ b : ℝ, 0 < b →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-b * y)) ∂ν) =
        ENNReal.ofReal (d⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-b * y) * descendingJumpTail jump y) := by
  let K := descendingJumpTail jump
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := descendingRenewalMeasure jump d
  let f := fun y : ℝ => d⁻¹ * K y
  have hmK : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (Iio_subset_Iio (neg_le_neg hab))
  have hf : Measurable f := by fun_prop
  have hf0 (y : ℝ) : 0 ≤ f y := mul_nonneg (inv_nonneg.mpr hd.le) ENNReal.toReal_nonneg
  have hdf : ν = μ.withDensity (fun y => ENNReal.ofReal (f y)) := rfl
  have hfI : Integrable f μ := hK.const_mul _
  have hνμ : ν ≪ μ := hdf ▸ withDensity_absolutelyContinuous _ _
  refine ⟨hνμ ?_, hνμ.trans Measure.absolutelyContinuous_restrict, ?_, ?_⟩
  · have hdis : Disjoint (Iio (0 : ℝ)) (Ioi 0) := Set.disjoint_left.mpr
      (fun x hx hy => (not_lt_of_ge (show 0 ≤ x from (show 0 < x from hy).le)) (show x < 0 from hx))
    simp [μ, Measure.restrict_apply measurableSet_Iio, hdis.inter_eq]
  · change ν univ < 1
    rw [hdf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfI (Filter.Eventually.of_forall hf0)]
    rw [show (∫ y, f y ∂μ) = d⁻¹ * (∫ y in Ioi (0 : ℝ), K y) by
      exact integral_const_mul _ _]
    exact (ENNReal.ofReal_lt_one).2 hgap
  · intro b hb
    let g := fun y : ℝ => Real.exp (-b * y)
    have hg : Measurable g := by fun_prop
    have hg0 (y : ℝ) : 0 ≤ g y := (Real.exp_pos _).le
    have hgf : Integrable (fun y => g y * f y) μ := by
      apply hfI.mono' ((hg.mul hf).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
      have hp : g y ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
          (le_of_lt (show 0 < y from hy)))
      change ‖g y * f y‖ ≤ f y
      rw [Real.norm_of_nonneg (mul_nonneg (hg0 y) (hf0 y))]
      exact mul_le_of_le_one_left (hf0 y) hp
    have hgf' : (fun y => g y * f y) = fun y => d⁻¹ * (g y * K y) := by
      funext y
      dsimp [f]
      ring
    change (∫⁻ y, ENNReal.ofReal (g y) ∂ν) =
      ENNReal.ofReal (d⁻¹ * ∫ y, g y * K y ∂μ)
    rw [hdf, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg.ennreal_ofReal]
    simp only [Pi.mul_apply]
    simp_rw [mul_comm (ENNReal.ofReal (f _)) (ENNReal.ofReal (g _)),
      ← ENNReal.ofReal_mul (hg0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hgf
      (Filter.Eventually.of_forall (fun y => mul_nonneg (hg0 y) (hf0 y))),
      hgf', integral_const_mul]
