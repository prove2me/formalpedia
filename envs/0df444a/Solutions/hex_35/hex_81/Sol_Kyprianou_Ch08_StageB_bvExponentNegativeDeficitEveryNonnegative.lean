-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvExponentNegativeDeficitEveryNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:40.234077+00:00
-- url     : https://prove2.me/submissions/906f97a8-317d-4477-9574-cf4fc7cedd21

import Theorems.hex_1f.hex_95.Thm_AvramDividend_Classical_levy_compensated_jump_integrable_nonneg
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

/-- At every nonnegative Laplace argument, the bounded-variation
    exponent is physical drift minus the actual negative jump deficit. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) (hBV : X.BoundedVariation)
    (b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (fun z : ℝ => 1 - Real.exp (b*z)) (Iio 0) X.ν ∧
      X.ψ b = X.drift*b - ∫ z in Iio (0 : ℝ), 1-Real.exp (b*z) ∂X.ν := by
  let μ := X.ν.restrict (Iio (0 : ℝ))
  let A : ℝ → ℝ := fun z => Real.exp (b*z)-1-b*z*(Ioo (-1 : ℝ) 1).indicator 1 z
  let B : ℝ → ℝ := fun z => b*(Ioo (-1 : ℝ) 0).indicator id z
  let G : ℝ → ℝ := fun z => 1-Real.exp (b*z)
  have hA : Integrable A μ := levy_compensated_jump_integrable_nonneg X b hb
  have hs : IntegrableOn (id : ℝ → ℝ) (Ioo (-1 : ℝ) 0) X.ν := by
    refine ⟨measurable_id.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [id_eq,Real.norm_eq_abs]
      using hBV.2
  have hsub : Ioo (-1 : ℝ) 0 ⊆ Iio (0 : ℝ) := Ioo_subset_Iio_self
  have hInd : Integrable ((Ioo (-1 : ℝ) 0).indicator (id : ℝ → ℝ)) μ := by
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, Measure.restrict_restrict_of_subset hsub]
    exact hs
  have hB : Integrable B μ := hInd.const_mul b
  have hsum : (fun z => A z+B z) =ᵐ[μ] fun z => -G z := by
    filter_upwards [self_mem_ae_restrict (μ := X.ν) (measurableSet_Iio (a := (0 : ℝ)))] with z hz
    have hz0 : z < 0 := hz
    by_cases hz1 : -1 < z
    · have h0 : z ∈ Ioo (-1 : ℝ) 0 := ⟨hz1,hz0⟩
      have h1 : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz1,hz0.trans zero_lt_one⟩
      simp only [A,B,G,indicator_of_mem h0,indicator_of_mem h1,Pi.one_apply,id_eq,mul_one]
      ring
    · have h0 : z ∉ Ioo (-1 : ℝ) 0 := fun hz => hz1 hz.1
      have h1 : z ∉ Ioo (-1 : ℝ) 1 := fun hz => hz1 hz.1
      simp only [A,B,G,indicator_of_notMem h0,indicator_of_notMem h1,mul_zero,sub_zero,add_zero]
      ring
  have hGn : Integrable (fun z => -G z) μ := (hA.add hB).congr hsum
  have hG : Integrable G μ := by
    apply hGn.neg.congr
    exact Eventually.of_forall fun z => by change -(-G z) = G z; rw [neg_neg]
  have hsumI : (∫ z, A z ∂μ) + (∫ z, B z ∂μ) = -(∫ z, G z ∂μ) := by
    rw [← integral_add hA hB, integral_congr_ae hsum, integral_neg]
  have hBI : (∫ z, B z ∂μ) = b * ∫ z in Ioo (-1 : ℝ) 0, z ∂X.ν := by
    dsimp only [B]
    rw [integral_const_mul, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    try rfl
  refine ⟨hG,?_⟩
  change X.c*b + X.σ^2*b^2/2 + (∫ z, A z ∂μ) =
    (X.c - ∫ z in Ioo (-1 : ℝ) 0, z ∂X.ν)*b - ∫ z, G z ∂μ
  rw [hBV.1]
  rw [hBI] at hsumI
  ring_nf at hsumI ⊢
  linarith
