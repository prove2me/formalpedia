-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_activity_psi_tail_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:57:10.386803+00:00
-- url     : https://prove2.me/submissions/2e641d96-1b80-423b-a0de-1938dc1a417a

import Theorems.hex_c2.hex_b2.Thm_LoeffenRenaud2010_Bridges_finite_activity_jump_tail_laplace
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hσ : X.σ = 0) (hfinite : X.ν (Iio (0 : ℝ)) < ⊤)
    (θ : ℝ) (hθ : 0 < θ) :
    X.ψ θ = θ * (X.drift -
      ∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * LoeffenRenaud2010.jumpTail X.ν x) := by
  let μ := X.ν.restrict (Iio (0 : ℝ))
  have hμ : μ univ = X.ν (Iio (0 : ℝ)) := Measure.restrict_apply_univ _
  letI : IsFiniteMeasure μ := ⟨by rwa [hμ]⟩
  let A (y : ℝ) := Real.exp (θ*y)
  let C := (Ioo (-1 : ℝ) 1).indicator (fun y : ℝ => y)
  have he : ∀ᵐ y ∂μ, y ∈ Iio (0 : ℝ) := ae_restrict_mem measurableSet_Iio
  have hA : Integrable A μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    change ‖Real.exp (θ*y)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hθ.le hy.le
  have hC : Integrable C μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable ?_
    refine ae_of_all _ (fun y => ?_)
    by_cases h : y ∈ Ioo (-1 : ℝ) 1
    · simpa only [C,Set.indicator_of_mem h,Real.norm_eq_abs,abs_le] using And.intro h.1.le h.2.le
    · simp [C,Set.indicator_of_notMem h]
  have htrunc : (∫ y, C y ∂μ) = ∫ y in Ioo (-1 : ℝ) 0, y ∂X.ν := by
    rw [show C = (Ioo (-1 : ℝ) 1).indicator (fun y => y) from rfl, integral_indicator measurableSet_Ioo]
    change (∫ y, y ∂((X.ν.restrict (Iio (0 : ℝ))).restrict (Ioo (-1 : ℝ) 1))) = _
    rw [Measure.restrict_restrict measurableSet_Ioo]
    congr 2
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans zero_lt_one⟩,h.2⟩
  have ht := LoeffenRenaud2010.Bridges.finite_activity_jump_tail_laplace μ θ hθ
  have htail : (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * (μ (Iio (-x))).toReal) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-θ*x) * LoeffenRenaud2010.jumpTail X.ν x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [μ,LoeffenRenaud2010.jumpTail]
    rw [Measure.restrict_apply measurableSet_Iio,
      inter_eq_left.mpr (Iio_subset_Iio (neg_nonpos.mpr hx.le))]
  have hrestrict : μ.restrict (Iio (0 : ℝ)) = μ := by
    simp only [μ,Measure.restrict_restrict measurableSet_Iio, inter_self]
  rw [htail,hrestrict] at ht
  have hInt : (∫ y : ℝ, (1 - Real.exp (θ*y))/θ ∂μ) =
      ((∫ _ : ℝ, (1 : ℝ) ∂μ) - ∫ y, A y ∂μ)/θ := by
    rw [integral_div]
    exact congrArg (fun z : ℝ => z/θ) (integral_sub (integrable_const _) hA)
  rw [hInt] at ht
  unfold SpectrallyNegativeLevy.ψ laplaceExponent SpectrallyNegativeLevy.drift
  rw [hσ,ht,← htrunc]
  have hK : (fun y : ℝ => Real.exp (θ*y) - 1 - θ*y*(Ioo (-1 : ℝ) 1).indicator 1 y) =
      fun y => A y - 1 - θ*C y := by
    funext y
    by_cases hh : y ∈ Ioo (-1 : ℝ) 1 <;> simp [A,C,Set.indicator,hh]
  rw [hK]
  change X.c*θ + 0^2*θ^2/2 + (∫ y, A y - 1 - θ*C y ∂μ) = _
  have hh : (∫ y, A y - 1 - θ * C y ∂μ) =
      (∫ y, A y - 1 ∂μ) - (∫ y, θ * C y ∂μ) :=
    integral_sub (f := fun y => A y - 1) (g := fun y => θ * C y)
      (hA.sub (integrable_const 1)) (hC.const_mul θ)
  have hc : (∫ y, A y - 1 ∂μ) = (∫ y, A y ∂μ) - ∫ _, (1 : ℝ) ∂μ :=
    integral_sub (f := A) (g := fun _ => 1) hA (integrable_const 1)
  rw [hh,hc,integral_const_mul]
  field_simp [hθ.ne']
  <;> ring
