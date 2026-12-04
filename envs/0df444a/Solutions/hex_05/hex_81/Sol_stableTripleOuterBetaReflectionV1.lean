-- Prove2me | solution 1 for stableTripleOuterBetaReflectionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:48:27.689208+00:00
-- url     : https://prove2.me/submissions/45fd73f8-3aae-4397-922c-6de87147afe6

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    (∫⁻ y : ℝ in Icc 0 1, ENNReal.ofReal ((1-y)^(a-1)*y^(-a)) ∂volume) =
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi*a)) := by
  let f (y : ℝ) := (1-y)^(a-1)*y^(-a)
  let g (y : ℝ) : ℂ := (y:ℂ)^((↑(1-a):ℂ)-1) * (1-(y:ℂ))^((a:ℂ)-1)
  have hg (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : g y = (f y:ℂ) := by
    have hny : 0 ≤ y := hy.1.le
    have hmy : 0 ≤ 1-y := sub_nonneg.mpr hy.2
    have hA : ((↑(1-a):ℂ)-1) = ((-a:ℝ):ℂ) := by push_cast; ring
    have hB : (a:ℂ)-1 = ((a-1:ℝ):ℂ) := by push_cast; ring
    have hC : (1-(y:ℂ)) = ((1-y:ℝ):ℂ) := by push_cast; ring
    unfold g f
    rw [hA,hB,hC,← Complex.ofReal_cpow hny,← Complex.ofReal_cpow hmy,← Complex.ofReal_mul,mul_comm]
  have hnonneg (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : 0 ≤ f y :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _) (Real.rpow_nonneg hy.1.le _)
  have hC : IntervalIntegrable g volume 0 1 :=
    Complex.betaIntegral_convergent (u := ((1-a:ℝ):ℂ)) (v := (a:ℂ))
      (by simpa using sub_pos.mpr h1) (by simpa using h0)
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hCg : IntegrableOn g (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp hC
  have hIf : IntegrableOn f (Ioc (0:ℝ) 1) := by
    apply hCg.norm.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    rw [hg y hy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnonneg y hy)]
  have hEq : Complex.betaIntegral ((1-a:ℝ):ℂ) (a:ℂ) =
      ((∫ y in Ioc (0:ℝ) 1, f y ∂volume : ℝ):ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le h01]
    change (∫ y in Ioc (0:ℝ) 1, g y ∂volume) = _
    calc
      _ = ∫ y in Ioc (0:ℝ) 1, (f y:ℂ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
        exact hg y hy
      _ = ((∫ y in Ioc (0:ℝ) 1, f y ∂volume : ℝ):ℂ) := by
        first | exact integral_complex_ofReal | exact integral_complex_ofReal.symm
  have hGamma := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := ((1-a:ℝ):ℂ)) (t := (a:ℂ)) (by simpa using sub_pos.mpr h1) (by simpa using h0)
  have hSum : (((1-a:ℝ):ℂ) + (a:ℂ)) = 1 := by push_cast; ring
  rw [hSum,Complex.Gamma_one,one_mul,hEq,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
    ← Complex.ofReal_mul] at hGamma
  have hGr := congrArg Complex.re hGamma
  simp only [Complex.ofReal_re] at hGr
  change (∫⁻ y : ℝ in Icc 0 1, ENNReal.ofReal (f y) ∂volume) = _
  rw [← restrict_Ioc_eq_restrict_Icc,← ofReal_integral_eq_lintegral_ofReal hIf
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      exact hnonneg y hy),
    ← hGr,mul_comm,Real.Gamma_mul_Gamma_one_sub]
