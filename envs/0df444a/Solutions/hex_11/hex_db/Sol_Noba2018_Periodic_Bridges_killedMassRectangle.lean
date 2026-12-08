-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedMassRectangle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:55.23456+00:00
-- url     : https://prove2.me/submissions/a4470881-16e9-4570-a799-705052e57247

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (q r δ : ℝ)
    (hq : 0 ≤ q) (hr : 0 < r) (hδ : 0 ≤ δ) :
    let M := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    M univ ≤ 1 ∧ Real.exp (-q*δ)*P.real {w | ENNReal.ofReal δ < τ w}*
      (1-Real.exp (-(r*δ))) ≤ M.real univ := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let Q := P.prod (expMeasure r)
  let E := {w : Ω × ℝ | ENNReal.ofReal w.2 < τ w.1}
  let D := fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))
  let M := Q.withDensity (E.indicator D)
  let A := {w : Ω | ENNReal.ofReal δ < τ w}
  let J := Icc (0:ℝ) δ
  have hA : MeasurableSet A := measurableSet_lt measurable_const hτ
  have h0 : expMeasure r (Iio (0:ℝ)) = 0 := by
    change volume.withDensity (exponentialPDF r) (Iio (0:ℝ)) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iio] with t ht
    exact exponentialPDF_of_neg ht
  have hPos : ∀ᵐ t : ℝ ∂expMeasure r, 0 ≤ t := by
    rw [ae_iff]
    simp only [not_le]
    exact h0
  have hQpos : ∀ᵐ w : Ω × ℝ ∂Q, 0 ≤ w.2 := by
    have H : Q.map Prod.snd = expMeasure r := by simp [Q]
    apply (ae_map_iff (measurable_snd.aemeasurable : AEMeasurable Prod.snd Q) (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))).mp
    rwa [H]
  have hJ : expMeasure r J = ENNReal.ofReal (1-Real.exp (-(r*δ))) := by
    have H : J =ᵐ[expMeasure r] Iic δ := by
      filter_upwards [hPos] with t ht
      change (0 ≤ t ∧ t ≤ δ) = (t ≤ δ)
      simp [ht]
    rw [measure_congr H, ← ofReal_cdf, cdf_expMeasure_eq hr, if_pos hδ]
  have hVE : M univ = ∫⁻ w, E.indicator D w ∂Q := by simp [M,withDensity_apply]
  have hUpper : M univ ≤ 1 := by
    rw [hVE, ← show (∫⁻ _ : Ω × ℝ, (1:ℝ≥0∞) ∂Q) = 1 by simp]
    apply lintegral_mono_ae
    filter_upwards [hQpos] with w hw
    by_cases h : w ∈ E
    · rw [indicator_of_mem h,← ENNReal.ofReal_one]
      change ENNReal.ofReal (Real.exp (-q*w.2)) ≤ ENNReal.ofReal 1
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hw))
    · rw [indicator_of_notMem h]
      exact zero_le
  refine ⟨hUpper,?_⟩
  have hJr : 0 ≤ 1-Real.exp (-(r*δ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hδ)))
  have hLower : ENNReal.ofReal (Real.exp (-q*δ))*Q (A ×ˢ J) ≤ M univ := by
    rw [← lintegral_indicator_const (hA.prod measurableSet_Icc),hVE]
    apply lintegral_mono
    intro w
    by_cases h : w ∈ A ×ˢ J
    · have hJ : 0 ≤ w.2 ∧ w.2 ≤ δ := h.2
      have hw : w ∈ E := (ENNReal.ofReal_le_ofReal hJ.2).trans_lt h.1
      rw [indicator_of_mem h, indicator_of_mem hw]
      change ENNReal.ofReal (Real.exp (-q*δ)) ≤ ENNReal.ofReal (Real.exp (-q*w.2))
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hJ.2 (neg_nonpos.mpr hq)))
    · rw [indicator_of_notMem h]
      exact zero_le
  have hfin : M univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hUpper
  have H := ENNReal.toReal_mono hfin hLower
  rw [Measure.prod_prod,hJ,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_ofReal hJr] at H
  exact (by simpa only [mul_assoc,Measure.real] using H)
