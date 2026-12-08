-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_lipschitz_generator_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:13:16.99913+00:00
-- url     : https://prove2.me/submissions/fd563e46-6b32-42f9-8c1d-54e186b1a110

import Theorems.hex_03.hex_06.Thm_LoeffenRenaud2010_Bridges_uniform_secant_error_of_lipschitz_derivative
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (f : ℝ → ℝ)
    (hf : Measurable f) (hC : ContDiffOn ℝ 1 f (Ioi 0))
    (hLip : LoeffenRenaud2010.LocallyLipschitzDerivative f) (x : ℝ) (hx : 0 < x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGrow : ∀ u ≤ x, |f u| ≤ A+B*|u|) :
    X.GeneratorIntegrable f x := by
  let d := min (x/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hdx : d < x := (show d ≤ x/2 from min_le_left _ _).trans_lt (by linarith)
  have ha : 0 < x-d := sub_pos.mpr hdx
  have haLE : x-d ≤ x := sub_le_self _ hd.le
  let J := SpectrallyNegativeLevy.generatorIntegrand f x
  have hJ : Measurable J := by
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    exact ((hf.comp (measurable_id.const_add x)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))
  obtain ⟨C,hC0,hCL⟩ := hLip (x-d) x ha haLE
  have hsub : Icc (x-d) x ⊆ Ioi 0 := fun _ hh => ha.trans_le hh.1
  have hNear (y : ℝ) (hy : y ∈ Ioo (-d) 0) : ‖J y‖ ≤ C*y^2 := by
    have hh : x+y ∈ Icc (x-d) x := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hsec := LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative f (x-d) x C hC0
      (hC.continuousOn.mono hsub)
      (fun z hz => (hC.differentiableOn (by norm_num) z (ha.trans hz.1)).differentiableAt
        (Ioi_mem_nhds (ha.trans hz.1))) hCL x (x+y) ⟨haLE,le_rfl⟩ hh (by linarith [hy.2])
    have htr : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.trans zero_lt_one⟩
    have H : J y = y*(slope f x (x+y)-deriv f x) := by
      dsimp [J,SpectrallyNegativeLevy.generatorIntegrand]
      simp only [indicator_of_mem htr,Pi.one_apply,mul_one,slope_def_field,show x+y-x = y by ring]
      field_simp [hy.2.ne] <;> ring
    rw [Real.norm_eq_abs,H,abs_mul,show y^2 = |y| * |y| by rw [← abs_mul,← pow_two,abs_of_nonneg (sq_nonneg _)]]
    rw [show x+y-x=y by ring] at hsec
    exact (mul_le_mul_of_nonneg_left hsec (abs_nonneg _)).trans_eq (by ring)
  have hBnear : IntegrableOn (fun y : ℝ => C*y^2) (Ioo (-d) 0) X.ν := by
    have hm : Integrable (fun y : ℝ => min 1 (y^2)) X.ν :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_const.min (measurable_id.pow_const (2 : ℕ)) (α := ℝ)).aestronglyMeasurable)
        (Eventually.of_forall (fun _ => le_min zero_le_one (sq_nonneg _)))).1 X.ν_integrable.ne
    have hm' : IntegrableOn (fun y : ℝ => C*min 1 (y^2)) (Ioo (-d) 0) X.ν := (hm.const_mul C).integrableOn
    refine hm'.congr_fun ?_ measurableSet_Ioo
    intro y hy
    change C*min 1 (y^2) = C*y^2
    have hy1 : -1 < y := by linarith [hy.1]
    rw [min_eq_right ((sq_lt_one_iff_abs_lt_one y).mpr (abs_lt.mpr ⟨hy1,hy.2.trans zero_lt_one⟩)).le]
  have hInear : IntegrableOn J (Ioo (-d) 0) X.ν :=
    hBnear.mono' hJ.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono hNear)
  obtain ⟨hFin,hFar⟩ := LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
    X.ν d hd hd1 X.ν_integrable hmean
  let D := A+B*|x|+|f x|
  let E := B+|deriv f x|
  have hBfar : IntegrableOn (fun y : ℝ => D+E*|y|) (Iic (-d)) X.ν :=
    (integrableOn_const (C := D) hFin.ne).add (hFar.const_mul E)
  have hFarBound (y : ℝ) (hy : y ∈ Iic (-d)) : ‖J y‖ ≤ D+E*|y| := by
    have hy0 : y ≤ 0 := (mem_Iic.mp hy).trans (neg_nonpos.mpr hd.le)
    have h1 := (hGrow (x+y) (add_le_of_nonpos_right hy0)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le x y) hB) A)
    have hInd : |(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
      by_cases hh : y ∈ Ioo (-1 : ℝ) 1 <;> simp [hh]
    have h2 : |deriv f x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ |deriv f x| * |y| := by
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left hInd (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_one _)
    change |f (x+y)-f x-deriv f x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ _
    let v := deriv f x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y
    have H1 : |f (x+y)-f x| ≤ |f (x+y)|+|f x| := by
      simpa only [← sub_eq_add_neg,abs_neg] using abs_add_le (f (x+y)) (-f x)
    have H2 : |f (x+y)-f x-v| ≤ |f (x+y)-f x|+|v| := by
      simpa only [← sub_eq_add_neg,abs_neg] using abs_add_le (f (x+y)-f x) (-v)
    have H := H2.trans (add_le_add H1 h2)
    dsimp [D,E]
    nlinarith
  have hIfar : IntegrableOn J (Iic (-d)) X.ν :=
    hBfar.mono' hJ.aestronglyMeasurable ((ae_restrict_mem measurableSet_Iic).mono hFarBound)
  have H : Iic (-d) ∪ Ioo (-d) 0 = Iio 0 := by
    ext y
    simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
    exact ⟨fun h => h.elim (fun h => h.trans_lt (neg_neg_of_pos hd)) And.right,
      fun h => (le_or_gt y (-d)).elim Or.inl (fun h' => Or.inr ⟨h',h⟩)⟩
  change IntegrableOn J (Iio (0 : ℝ)) X.ν
  rw [← H]
  exact hIfar.union hInear
