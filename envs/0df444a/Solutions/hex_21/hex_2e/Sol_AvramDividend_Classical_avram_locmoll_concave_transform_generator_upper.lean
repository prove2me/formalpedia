-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_concave_transform_generator_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:18:47.306848+00:00
-- url     : https://prove2.me/submissions/8ea5271c-224c-4b5b-870b-abcb1b917041

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Concave truncation preserves the upper generator comparison. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (w l φ : ℝ → ℝ) (y : ℝ)
    (hw : ContDiffAt ℝ 2 w y) (hl : ContDiffAt ℝ 2 l y)
    (hφ : ContDiff ℝ 2 φ) (hφ0 : 0 ≤ φ 0)
    (htan : ∀ u v : ℝ, φ v - φ u ≤ deriv φ u * (v - u))
    (hφ2 : ∀ u : ℝ, iteratedDeriv 2 φ u ≤ 0)
    (hwI : X.GeneratorIntegrable w y) (hlI : X.GeneratorIntegrable l y)
    (hVI : X.GeneratorIntegrable (fun t => l t + φ (w t - l t)) y) :
    let V : ℝ → ℝ := fun t => l t + φ (w t - l t)
    let a := deriv φ (w y - l y)
    X.generator V y - q * V y ≤
      a * (X.generator w y - q * w y) + (1 - a) * (X.generator l y - q * l y) := by
  intro V a
  let d : ℝ → ℝ := fun t => w t - l t
  have hd : ContDiffAt ℝ 2 d y := hw.sub hl
  have hw' := hw.differentiableAt (by norm_num)
  have hl' := hl.differentiableAt (by norm_num)
  have hd' := hd.differentiableAt (by norm_num)
  have hw2 := (hw.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hl2 := (hl.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hd2 := (hd.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hd1 : deriv d y = deriv w y - deriv l y := deriv_sub hw' hl'
  have he : deriv d =ᶠ[𝓝 y] fun t => deriv w t - deriv l t := by
    filter_upwards [hw.eventually (by norm_num),hl.eventually (by norm_num)] with t hwt hlt
    exact deriv_sub (hwt.differentiableAt (by norm_num))
      (hlt.differentiableAt (by norm_num))
  have hdd : deriv (deriv d) y = deriv (deriv w) y - deriv (deriv l) y := by
    rw [he.deriv_eq]
    exact deriv_sub hw2 hl2
  have hVd : deriv V =ᶠ[𝓝 y] fun t => deriv l t + deriv φ (d t)*deriv d t := by
    filter_upwards [hl.eventually (by norm_num),hd.eventually (by norm_num)] with t hlt hdt
    exact ((hlt.differentiableAt (by norm_num)).hasDerivAt.add
      ((hφ.differentiable (by norm_num) (d t)).hasDerivAt.comp t
        (hdt.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hV1 : deriv V y = a*deriv w y + (1-a)*deriv l y := by
    rw [hVd.eq_of_nhds,hd1]
    change deriv l y + a*(deriv w y-deriv l y) = _
    ring
  have hP : HasDerivAt (fun t => deriv φ (d t))
      (deriv (deriv φ) (d y)*deriv d y) y :=
    (hφ.differentiable_deriv_two (d y)).hasDerivAt.comp y hd'.hasDerivAt
  have hDD := ((hl2.hasDerivAt.add (hP.mul hd2.hasDerivAt)).congr_of_eventuallyEq hVd).deriv
  have hSecond (f : ℝ → ℝ) : iteratedDeriv 2 f y = deriv (deriv f) y := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have hSecondφ : iteratedDeriv 2 φ (d y) = deriv (deriv φ) (d y) := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  have hV2 : iteratedDeriv 2 V y =
      a*iteratedDeriv 2 w y+(1-a)*iteratedDeriv 2 l y+
        iteratedDeriv 2 φ (d y)*(deriv d y)^2 := by
    rw [hSecond,hDD,hdd,hSecond,hSecond,hSecondφ]
    change deriv (deriv l) y +
        (deriv (deriv φ) (d y)*deriv d y*deriv d y+
          a*(deriv (deriv w) y-deriv (deriv l) y)) = _
    ring
  let J (f : ℝ → ℝ) (z : ℝ) := SpectrallyNegativeLevy.generatorIntegrand f y z
  have hjw : Integrable (J w) (X.ν.restrict (Iio 0)) := hwI
  have hjl : Integrable (J l) (X.ν.restrict (Iio 0)) := hlI
  have hjV : Integrable (J V) (X.ν.restrict (Iio 0)) := hVI
  have hjp (z : ℝ) : J V z ≤ a*J w z+(1-a)*J l z := by
    have ht := htan (d y) (d (y+z))
    change φ (d (y+z))-φ (d y) ≤ a*(d (y+z)-d y) at ht
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    rw [hV1]
    dsimp [V,d] at *
    nlinarith only [ht]
  have hj : (∫ z in Iio (0 : ℝ), J V z ∂X.ν) ≤
      a*(∫ z in Iio (0 : ℝ), J w z ∂X.ν)+
        (1-a)*(∫ z in Iio (0 : ℝ), J l z ∂X.ν) := by
    calc
      _ ≤ ∫ z in Iio (0 : ℝ), a*J w z+(1-a)*J l z ∂X.ν :=
        integral_mono_ae hjV ((hjw.const_mul a).add (hjl.const_mul (1-a)))
          (Eventually.of_forall hjp)
      _ = _ := by
        rw [integral_add (hjw.const_mul a) (hjl.const_mul (1-a)),
          integral_const_mul,integral_const_mul]
  have hdsc : a*w y+(1-a)*l y ≤ V y := by
    have ht := htan (d y) 0
    change φ 0-φ (d y) ≤ a*(0-d y) at ht
    dsimp [V,d] at *
    linarith
  have hdiscount := mul_le_mul_of_nonneg_left hdsc hq
  have hgauss : X.σ^2/2*(iteratedDeriv 2 φ (d y)*(deriv d y)^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (hφ2 _) (sq_nonneg _))
  unfold SpectrallyNegativeLevy.generator
  rw [hV1,hV2]
  change X.σ^2/2*(a*iteratedDeriv 2 w y+(1-a)*iteratedDeriv 2 l y+
      iteratedDeriv 2 φ (d y)*(deriv d y)^2)+X.c*(a*deriv w y+(1-a)*deriv l y)+
      (∫ z in Iio (0 : ℝ), J V z ∂X.ν)-q*V y ≤
    a*(X.σ^2/2*iteratedDeriv 2 w y+X.c*deriv w y+
      (∫ z in Iio (0 : ℝ), J w z ∂X.ν)-q*w y)+
    (1-a)*(X.σ^2/2*iteratedDeriv 2 l y+X.c*deriv l y+
      (∫ z in Iio (0 : ℝ), J l z ∂X.ν)-q*l y)
  nlinarith only [hj,hdiscount,hgauss]
