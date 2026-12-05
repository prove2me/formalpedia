-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegative_levy_laplace_determines_path_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:45.671101+00:00
-- url     : https://prove2.me/submissions/adc25c3e-20fd-499e-9b9a-d32dad8cb6e2

import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public
import Theorems.hex_ec.hex_ab.Thm_Kyprianou_Ch02_levyWholePathLawEqOfMarginalLawsV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

/-- Laplace-transform agreement at every time determines the whole
path law of nonnegative real Lévy processes. -/
theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Λ → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hXpos : ∀ t, 0 ≤ᵐ[P] X t) (hYpos : ∀ t, 0 ≤ᵐ[Q] Y t)
    (hLap : ∀ (t : ℝ≥0) (q : ℝ), 0 < q →
      (∫ w, Real.exp (-q * X t w) ∂P) = ∫ w, Real.exp (-q * Y t w) ∂Q) :
    P.map (fun w t => X t w) = Q.map (fun w t => Y t w) := by
  apply Kyprianou.Ch02.levyWholePathLawEqOfMarginalLawsV1 P Q X Y hX hY
  intro t
  haveI : IsProbabilityMeasure (P.map (X t)) :=
    ⟨by rw [Measure.map_apply (hXm t) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  haveI : IsProbabilityMeasure (Q.map (Y t)) :=
    ⟨by rw [Measure.map_apply (hYm t) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Kyprianou.Ch08.StageB.p2m81_finite_measure_eq_of_positive_laplace_eq_public
    (P.map (X t)) (Q.map (Y t)) ?_ ?_ ?_
  · rw [Measure.map_apply (hXm t) measurableSet_Iio]
    have hz : (X t ⁻¹' Iio (0 : ℝ))ᶜ ∈ ae P := by
      filter_upwards [hXpos t] with w hw
      exact not_lt.mpr hw
    simpa only [compl_compl] using mem_ae_iff.mp hz
  · rw [Measure.map_apply (hYm t) measurableSet_Iio]
    have hz : (Y t ⁻¹' Iio (0 : ℝ))ᶜ ∈ ae Q := by
      filter_upwards [hYpos t] with w hw
      exact not_lt.mpr hw
    simpa only [compl_compl] using mem_ae_iff.mp hz
  · intro q hq
    have hm : Measurable (fun x : ℝ => Real.exp (-q * x)) := by fun_prop
    have hN {Γ : Type} [MeasurableSpace Γ] (R : Measure Γ) [IsProbabilityMeasure R]
        (Z : Γ → ℝ) (hmZ : Measurable Z) (hZ : 0 ≤ᵐ[R] Z) :
        (∫⁻ x, ENNReal.ofReal (Real.exp (-q * x)) ∂ (R.map Z)) =
          ENNReal.ofReal (∫ z, Real.exp (-q * Z z) ∂ R) := by
      rw [lintegral_map hm.ennreal_ofReal hmZ]
      symm
      have hI : Integrable (fun z => Real.exp (-q * Z z)) R := by
        refine Integrable.of_bound (hm.comp hmZ).aestronglyMeasurable 1 ?_
        filter_upwards [hZ] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        change 0 ≤ Z z at hz
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hz)
      apply ofReal_integral_eq_lintegral_ofReal hI
      exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
    rw [hN P (X t) (hXm t) (hXpos t), hN Q (Y t) (hYm t) (hYpos t), hLap t q hq]
