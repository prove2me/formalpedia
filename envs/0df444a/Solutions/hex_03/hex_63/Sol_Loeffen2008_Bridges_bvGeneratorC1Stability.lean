-- Prove2me | solution 1 for Loeffen2008.Bridges.bvGeneratorC1Stability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:28.827456+00:00
-- url     : https://prove2.me/submissions/16178238-69a4-4e02-ba7b-c4b4d583aa5d

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f g : ℝ → ℝ) (ε : ℝ), 0 ≤ ε →
      ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ y, |g y-f y| ≤ ε) → (∀ y, |deriv g y-deriv f y| ≤ ε) →
      ∀ x : ℝ, X.GeneratorIntegrable f x →
        X.GeneratorIntegrable g x ∧ |X.generator g x-X.generator f x| ≤ K*ε := by
  let μ := X.ν.restrict (Iio (0:ℝ))
  let m := fun z : ℝ => min 1 |z|
  have hQ : Integrable (fun z : ℝ => min 1 (z^2)) X.ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 X.ν_integrable⟩
    intro z; positivity
  have hSmall : IntegrableOn (fun z : ℝ => |z|) (Ioo (-1 : ℝ) 0) X.ν :=
    ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => abs_nonneg z))).2 hBV.2⟩
  have hm : Integrable m μ := by
    have HI := (hSmall.integrable_indicator measurableSet_Ioo).add hQ
    apply HI.integrableOn.mono' (by dsimp [m]; fun_prop)
    filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with z hz0
    have hz : z < 0 := hz0
    change ‖min 1 |z|‖ ≤ (Ioo (-1:ℝ) 0).indicator (fun z => |z|) z + min 1 (z^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases h : -1 < z
    · rw [indicator_of_mem (show z ∈ Ioo (-1:ℝ) 0 from ⟨h,hz⟩)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
    · have h' : (1:ℝ) ≤ |z| := by rw [abs_of_neg hz]; linarith
      have hh : (1:ℝ) ≤ z^2 := by nlinarith
      rw [min_eq_left h',min_eq_left hh,indicator_of_notMem (fun hz' => h hz'.1),zero_add]
  let J := ∫ z, m z ∂μ
  have hJ : 0 ≤ J := integral_nonneg (by intro z; exact le_min zero_le_one (abs_nonneg z))
  refine ⟨|X.c|+2*J,by positivity,?_⟩
  intro f g ε hε hf hg hfg hdf x hFx
  let w := g-f
  have hd : Differentiable ℝ w := (hg.differentiable (by norm_num)).sub (hf.differentiable (by norm_num))
  have hWd (z : ℝ) : deriv w z = deriv g z-deriv f z :=
    deriv_sub ((hg.differentiable (by norm_num)) z) ((hf.differentiable (by norm_num)) z)
  have hWb (z : ℝ) : |deriv w z| ≤ ε := by rw [hWd]; exact hdf z
  have hLip (z : ℝ) (hz : z < 0) : |w (x+z)-w x| ≤ ε*|z| := by
    have H₁ := image_sub_le_mul_sub_of_deriv_le hd (fun t => (abs_le.mp (hWb t)).2)
      (show x+z ≤ x by linarith)
    have H₂ := image_sub_le_mul_sub_of_deriv_le hd.neg
      (f := fun t => -w t) (C := ε) (fun t => by rw [deriv.fun_neg]; linarith [(abs_le.mp (hWb t)).1])
      (show x+z ≤ x by linarith)
    rw [abs_of_neg hz]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let C := (Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ)
  let A := SpectrallyNegativeLevy.generatorIntegrand f x
  let B := SpectrallyNegativeLevy.generatorIntegrand g x
  let Δ := fun z => B z-A z
  have hMeas (u : ℝ → ℝ) (hh : Continuous u) :
      Measurable (SpectrallyNegativeLevy.generatorIntegrand u x) := by
    unfold SpectrallyNegativeLevy.generatorIntegrand
    have hh' := hh.measurable
    have hcut : MeasurableSet (Ioo (-1:ℝ) 1) := measurableSet_Ioo
    fun_prop
  have hDE (z : ℝ) : Δ z = w (x+z)-w x-deriv w x*z*C z := by
    simp only [Δ,B,A,SpectrallyNegativeLevy.generatorIntegrand,w,Pi.sub_apply,hWd,C]
    ring
  have tri (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hbound (z : ℝ) (hz : z < 0) : |Δ z| ≤ (2*ε)*m z := by
    rw [hDE]
    by_cases H : -1 < z
    · have hcut : C z = 1 := indicator_of_mem (show z ∈ Ioo (-1:ℝ) 1 from ⟨H,hz.trans zero_lt_one⟩) _
      have hmin : m z = |z| := by dsimp [m]; rw [min_eq_right]; rw [abs_of_neg hz]; linarith
      rw [hcut,mul_one,hmin]
      refine (tri _ _).trans ?_
      rw [abs_mul]
      linarith [hLip z hz,mul_le_mul_of_nonneg_right (hWb x) (abs_nonneg z)]
    · have hcut : C z = 0 := indicator_of_notMem (fun hz' => H hz'.1) _
      have hmin : m z = 1 := by dsimp [m]; rw [min_eq_left]; rw [abs_of_neg hz]; linarith
      rw [hcut,mul_zero,sub_zero,hmin,mul_one]
      exact (tri _ _).trans (by have A := hfg (x+z); have B := hfg x; change |w (x+z)| ≤ ε at A; change |w x| ≤ ε at B; linarith)
  have hDi : Integrable Δ μ := by
    apply (hm.const_mul (2*ε)).mono' ((hMeas g hg.continuous).sub (hMeas f hf.continuous)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
    change ‖Δ z‖ ≤ (2*ε)*m z
    simpa only [Real.norm_eq_abs] using hbound z hz
  have hBi : X.GeneratorIntegrable g x := by
    change Integrable B μ
    apply (hFx.add hDi).congr
    exact Eventually.of_forall (fun z => by change A z+(B z-A z)=B z; ring)
  refine ⟨hBi,?_⟩
  have hI : |∫ z, Δ z ∂μ| ≤ 2*ε*J := by
    refine abs_integral_le_integral_abs.trans ?_
    have H := integral_mono_ae hDi.abs (hm.const_mul (2*ε)) (by
      filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with z hz
      exact hbound z hz)
    rwa [integral_const_mul] at H
  have hRe : X.generator g x-X.generator f x =
      X.c*(deriv g x-deriv f x)+(∫ z, Δ z ∂μ) := by
    unfold SpectrallyNegativeLevy.generator
    rw [hBV.1]
    have H : (∫ z, Δ z ∂μ) = (∫ z, B z ∂μ)-(∫ z, A z ∂μ) :=
      integral_sub hBi hFx
    rw [H]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul,zero_add]
    change X.c * deriv g x + (∫ z, B z ∂μ) -
      (X.c * deriv f x + (∫ z, A z ∂μ)) = _
    ring
  rw [hRe]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have H := mul_le_mul_of_nonneg_left (hdf x) (abs_nonneg X.c)
  linarith [hI,H]
