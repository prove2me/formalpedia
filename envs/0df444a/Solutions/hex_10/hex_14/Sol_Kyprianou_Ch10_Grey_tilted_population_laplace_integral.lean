-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.tilted_population_laplace_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:16:46.492481+00:00
-- url     : https://prove2.me/submissions/9150da5c-6674-4823-a196-3606dfcf7d67

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ρ : ℝ) (x t θ : Time)
    (hx : 0 < x) (hI : Integrable (fun w => (Y.process t w).toReal) (Y.law x)) :
    (∫⁻ w, expNegMass θ (Y.process t w) ∂
      (Y.law x).withDensity (populationDensity Y ρ x t)) =
      ENNReal.ofReal (Real.exp (ρ*(t : ℝ)) / (x : ℝ) *
        ∫ w, (Y.process t w).toReal * Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x) := by
  let P := Y.law x
  let Z := fun w => (Y.process t w).toReal
  let f := fun w => Real.exp (-(θ : ℝ) * Z w)
  let L := fun w => Z w * f w
  let c := Real.exp (ρ*(t : ℝ)) / (x : ℝ)
  have hc : 0 ≤ c := div_nonneg (Real.exp_pos _).le x.coe_nonneg
  have hZm : Measurable Z := (Y.measurable_coordinate t).ennreal_toReal
  have hF (w : Ω) : f w ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)
  have hL : Integrable L P := by
    refine hI.mono' ?_ (Eventually.of_forall fun w => ?_)
    · have h : Measurable L := by dsimp [L,f]; fun_prop
      exact h.aestronglyMeasurable
    · have h0 : 0 ≤ Z w := ENNReal.toReal_nonneg
      have hLp : 0 ≤ L w := mul_nonneg h0 (Real.exp_pos _).le
      rw [Real.norm_eq_abs,abs_of_nonneg hLp]
      exact mul_le_of_le_one_right h0 (hF w)
  have hm : Measurable (fun w => expNegMass θ (Y.process t w)) := by
    have hK : Measurable (expNegMass θ) := by
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    exact hK.comp (Y.measurable_coordinate t)
  have hmD : Measurable (populationDensity Y ρ x t) := by
    change Measurable (fun w => ENNReal.ofReal (Real.exp (ρ*(t : ℝ)) * Z w / (x : ℝ)))
    exact ENNReal.continuous_ofReal.measurable.comp ((hZm.const_mul _).div_const _)
  rw [lintegral_withDensity_eq_lintegral_mul P hmD hm]
  change (∫⁻ w, populationDensity Y ρ x t w * expNegMass θ (Y.process t w) ∂P) =
    ENNReal.ofReal (c * ∫ w, L w ∂P)
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hL.const_mul c)
    (Eventually.of_forall fun w => mul_nonneg hc (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le))]
  apply lintegral_congr
  intro w
  by_cases hw : Y.process t w = ⊤
  · simp [Z,L,populationDensity,expNegMass,hw]
  · have he : Real.exp (ρ*(t : ℝ)) * Z w / (x : ℝ) = c * Z w := by
      simp only [c,div_eq_mul_inv]; ring
    simp only [populationDensity,expNegMass,hw,if_false]
    rw [← neg_mul]
    change ENNReal.ofReal (Real.exp (ρ*(t : ℝ)) * Z w / (x : ℝ)) * ENNReal.ofReal (f w) =
      ENNReal.ofReal (c * L w)
    rw [he,← ENNReal.ofReal_mul (mul_nonneg hc ENNReal.toReal_nonneg)]
    congr 1
    simp only [L,Z,mul_assoc]
