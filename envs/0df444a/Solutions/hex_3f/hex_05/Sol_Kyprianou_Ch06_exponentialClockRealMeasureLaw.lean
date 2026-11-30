-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialClockRealMeasureLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:23:06.994777+00:00
-- url     : https://prove2.me/submissions/02603078-f2f5-417b-a383-5c6afd53f2e9

import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real)))) :
    Measure.map (fun w => (e w : Real)) P = expMeasure p := by
  have hm : Measurable (fun w => (e w : Real)) := by fun_prop
  let mu := Measure.map (fun w => (e w : Real)) P
  let : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map hm.aemeasurable
  let : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  change mu = expMeasure p
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_expMeasure_eq hp, cdf_eq_real, measureReal_def]
  change (Measure.map (fun w => (e w : Real)) P (Iic x)).toReal = _
  rw [Measure.map_apply hm measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]
    let t : NNReal := ⟨x,hx⟩
    have hA : MeasurableSet {w | t < e w} := measurableSet_lt measurable_const he
    have hC : (fun w => (e w : Real)) ⁻¹' Iic x = {w | t < e w}ᶜ := by
      ext w
      change (e w : Real) ≤ x ↔ ¬ t < e w
      exact Iff.symm not_lt
    rw [hC, measure_compl hA (measure_ne_top P _), measure_univ, hExp t]
    have ht : (t : Real) = x := rfl
    rw [ht]
    have hle : ENNReal.ofReal (Real.exp (-p * x)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hx))
    rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rw [if_neg hx]
    have hC : (fun w => (e w : Real)) ⁻¹' Iic x = ∅ := by
      ext w
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact fun h => hx ((e w).2.trans h)
    simp [hC]
