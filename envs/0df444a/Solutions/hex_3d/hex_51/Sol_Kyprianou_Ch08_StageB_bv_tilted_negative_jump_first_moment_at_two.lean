-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bv_tilted_negative_jump_first_moment_at_two
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:19.286669+00:00
-- url     : https://prove2.me/submissions/676f14c9-3871-435e-b36e-8c4d1bee2e87

import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Theorems.hex_68.hex_41.Thm_AvramDividend_Classical_avram_redux14_original_bv_levy_exp_deficit_integrable
import Theorems.hex_ab.hex_7d.Thm_AvramDividend_Classical_esscher_large_negative_first_moment_integrable
import Theorems.hex_51.hex_0a.Thm_Kyprianou_Ch08_StageB_tilted_deficit_derivative_first_moment_at_two

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08.StageB

/-- At the positive tilt two, the tilted first negative jump moment
is the physical BV drift minus the derivative of the exponent. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (hBV : X.BoundedVariation)
    (hLarge : X.ν (Iic (-1 : ℝ)) < ⊤)
    (m : ℝ) (hm : HasDerivAt X.ψ m 2) :
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) ∂X.ν) =
      ENNReal.ofReal (X.drift - m) := by
  let μ := X.ν.restrict (Iio (0 : ℝ))
  let G (a z : ℝ) := 1 - Real.exp (a * z)
  let G' (a z : ℝ) := (-z) * Real.exp (a * z)
  have hFm (a : ℝ) : Measurable (G a) := by dsimp [G]; fun_prop
  have hF'm (a : ℝ) : Measurable (G' a) := by dsimp [G']; fun_prop
  have hNeg : ∀ᵐ z ∂μ, z < 0 := self_mem_ae_restrict measurableSet_Iio
  have hIn : Integrable (G 2) μ := by
    have hOne := avram_redux14_original_bv_levy_exp_deficit_integrable X hBV
    refine (hOne.const_mul (2 : ℝ)).mono' (hFm 2).aestronglyMeasurable ?_
    filter_upwards [hNeg] with z hz
    have hzE : Real.exp z ≤ 1 := Real.exp_le_one_iff.mpr hz.le
    have h2E : Real.exp (2 * z) = Real.exp z * Real.exp z := by
      rw [← Real.exp_add]; congr 1; ring
    change ‖1 - Real.exp (2 * z)‖ ≤ 2 * (1 - Real.exp z)
    rw [h2E, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by nlinarith [Real.exp_pos z]))]
    nlinarith
  have hBoundInt : Integrable (G' 1) μ := by
    have hL : IntegrableOn (G' 1) (Iic (-1 : ℝ)) X.ν := by
      simpa only [G', one_mul] using esscher_large_negative_first_moment_integrable X.ν 1 zero_lt_one hLarge
    let νs := X.ν.restrict (Ioo (-1 : ℝ) 0)
    have hsm : Integrable (fun z : ℝ => |z|) νs := by
      refine ⟨measurable_id.abs.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => abs_nonneg z)]
      exact hBV.2
    have hS : IntegrableOn (G' 1) (Ioo (-1 : ℝ) 0) X.ν := by
      refine hsm.mono' (hF'm 1).aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict (μ := X.ν)
        (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0))] with z hz
      have hz' : z ≤ 0 := hz.2.le
      simp only [G', one_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr hz')
    have hUS : Iic (-1 : ℝ) ∪ Ioo (-1 : ℝ) 0 = Iio 0 := by
      ext x
      simp only [mem_union, mem_Iic, mem_Ioo, mem_Iio]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro hx
        by_cases h : x ≤ -1
        · exact Or.inl h
        · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    change IntegrableOn (G' 1) (Iio 0) X.ν
    rw [← hUS]
    exact hL.union hS
  have hBI : IntegrableOn (fun z : ℝ => (-z) * Real.exp z) (Iio 0) X.ν := by
    simpa only [G', μ, IntegrableOn, one_mul] using hBoundInt
  exact tilted_deficit_derivative_first_moment_at_two X.ν X.drift m X.ψ hm hIn hBI
    (fun a ha => bv_exponent_negative_jump_deficit_exact X hBV a ha.le)
