-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_scale_primitive_weighted_jump_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:19:44.978116+00:00
-- url     : https://prove2.me/submissions/49c16267-9490-4b21-be71-b409c9b755bb

import Theorems.hex_5e.hex_62.Thm_LoeffenRenaud2010_Bridges_fubini_fixed_sign_kernel
import Theorems.hex_59.hex_30.Thm_LoeffenRenaud2010_Bridges_monotone_primitive_compensated_sign
import Theorems.hex_e2.hex_63.Thm_AvramDividend_Classical_avram_wave4_p2_source_scale_primitive_shifted_laplace_integrable
import Theorems.hex_45.hex_9c.Thm_AvramDividend_Classical_avram_wave4_p2_source_scale_primitive_shifted_laplace_transform
import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (θ : ℝ) (hθ : 0 < θ) (hqθ : q < X.ψ θ)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))] :
    let I := LoeffenRenaud2010.integratedScale W
    let c := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
    let J := fun x => ∫ y in Iio (0 : ℝ), I (x+y)-I x-W x*y*c y ∂X.ν
    IntegrableOn (fun x => Real.exp (-(θ*x))*J x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*J x) =
        (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1-θ*y*c y ∂X.ν)*((X.ψ θ-q)⁻¹/θ) := by
  let I := LoeffenRenaud2010.integratedScale W
  let c := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  let J := fun x => ∫ y in Iio (0 : ℝ), I (x+y)-I x-W x*y*c y ∂X.ν
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := X.ν.restrict (Iio 0)
  let E := fun x => Real.exp (-(θ*x))
  let K := fun x y => E x*(I (x+y)-I x-W x*y*c y)
  let A := (X.ψ θ-q)⁻¹
  let H := fun y => (Real.exp (θ*y)-1-θ*y*c y)*(A/θ)
  have hWM : Monotone W := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact hW.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [hW.1 x (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · exact hW.2.1 y hy
      · rw [hW.1 y (lt_of_not_ge hy)]
  have hW0 (x : ℝ) : 0 ≤ W x := by
    by_cases hx : 0 ≤ x
    · exact hW.2.1 x hx
    · rw [hW.1 x (lt_of_not_ge hx)]
  have hI : Continuous I := intervalIntegral.continuous_primitive
    (fun _ _ => hWM.intervalIntegrable) 0
  have hc : Measurable c := measurable_const.indicator measurableSet_Ioo
  have hE : Measurable E := by fun_prop
  have hM : Measurable (Function.uncurry K) := by
    change Measurable (fun p : ℝ × ℝ => E p.1*(I (p.1+p.2)-I p.1-W p.1*p.2*c p.2))
    exact (hE.comp measurable_fst).mul (((hI.measurable.comp (measurable_fst.add measurable_snd)).sub
      (hI.measurable.comp measurable_fst)).sub (((hWM.measurable.comp measurable_fst).mul measurable_snd).mul
      (hc.comp measurable_snd)))
  have hHA : IntegrableOn (fun y => Real.exp (θ*y)-1-θ*y*c y) (Iio 0) X.ν :=
    AvramDividend.Classical.levy_compensated_jump_integrable_nonneg X θ hθ.le
  have hHA' : Integrable H ν := hHA.mul_const (A/θ)
  obtain ⟨hWI,hWL⟩ := hW.2.2.2.2 θ hθ.le hqθ
  have hIshift (y : ℝ) (hy : y ≤ 0) : IntegrableOn (fun x => E x*I (x+y)) (Ioi 0) :=
    AvramDividend.Classical.avram_wave4_p2_source_scale_primitive_shifted_laplace_integrable X q W hW θ y hθ hqθ hy
  have hIshiftL (y : ℝ) (hy : y ≤ 0) : (∫ x in Ioi (0 : ℝ), E x*I (x+y)) =
    Real.exp (θ*y)*(A/θ) :=
    AvramDividend.Classical.avram_wave4_p2_source_scale_primitive_shifted_laplace_transform X q W hW θ y hθ hqθ hy
  have hi0 : IntegrableOn (fun x => E x*I x) (Ioi 0) := by simpa using hIshift 0 le_rfl
  have hi0L : (∫ x in Ioi (0 : ℝ), E x*I x) = A/θ := by simpa using hIshiftL 0 le_rfl
  have hSlice : ∀ᵐ y ∂ν, Integrable (fun x => K x y) μ ∧
      ((∀ᵐ x ∂μ, 0 ≤ K x y) ∨ ∀ᵐ x ∂μ, K x y ≤ 0) ∧ (∫ x, K x y ∂μ) = H y := by
    filter_upwards [ae_restrict_mem (μ := X.ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
    have hy' : y < 0 := hy
    have hh (x : ℝ) : K x y = E x*I (x+y)-E x*I x-(E x*W x)*(y*c y) := by dsimp [K]; ring
    have hk : IntegrableOn (fun x => (E x*W x)*(y*c y)) (Ioi 0) := hWI.mul_const _
    refine ⟨?_,?_,?_⟩
    · simp_rw [hh]
      exact ((hIshift y hy'.le).sub hi0).sub hk
    · by_cases h : y ≤ -1
      · right
        exact Eventually.of_forall (fun t => mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by
          simpa only [I,c,LoeffenRenaud2010.integratedScale] using
            (LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign W
              (fun _ _ => hWM.intervalIntegrable) hW0 hWM t y hy').1 h))
      · left
        exact Eventually.of_forall (fun t => mul_nonneg (Real.exp_nonneg _) (by
          simpa only [I,c,LoeffenRenaud2010.integratedScale] using
            (LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign W
              (fun _ _ => hWM.intervalIntegrable) hW0 hWM t y hy').2 (lt_of_not_ge h)))
    · change (∫ x in Ioi (0 : ℝ), K x y) = _
      simp_rw [hh]
      rw [integral_sub (f := fun x => E x*I (x+y)-E x*I x) (g := fun x => E x*W x*(y*c y))
        ((hIshift y hy'.le).sub hi0) hk,
        integral_sub (f := fun x => E x*I (x+y)) (g := fun x => E x*I x) (hIshift y hy'.le) hi0,
        integral_mul_const,hIshiftL y hy'.le,hi0L]
      change (∫ x in Ioi (0 : ℝ), E x*W x) = A at hWL
      rw [hWL]
      dsimp [H]
      field_simp [hθ.ne'] <;> ring
  obtain ⟨hInt,hEq⟩ := LoeffenRenaud2010.Bridges.fubini_fixed_sign_kernel μ ν K H hM.aestronglyMeasurable hHA' hSlice
  have he (x : ℝ) : (∫ y, K x y ∂ν) = E x*J x := by
    unfold K J
    rw [integral_const_mul]
  simp_rw [he] at hEq
  have hIR : Integrable (fun x => ∫ y, K x y ∂ν) μ := hInt.integral_prod_left
  simp_rw [he] at hIR
  refine ⟨hIR,?_⟩
  change (∫ x, E x*J x ∂μ) = _
  rw [hEq]
  exact integral_mul_const _ _
