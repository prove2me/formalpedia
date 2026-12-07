-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_exponential_killing_clock_all_rates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:49:24.131578+00:00
-- url     : https://prove2.me/submissions/d27aeb84-94b4-4e9a-bb85-3b9a0e55833b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (k : Time) :
    ∃ Q : Measure Mass, IsProbabilityMeasure Q ∧ Killing.HasExponentialKilling Q id k := by
  by_cases hk : k = 0
  · refine ⟨Measure.dirac ⊤,inferInstance,?_⟩
    intro t
    rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_id)]
    simp [hk]
  · have hk' : 0 < (k : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk)
    let P := expMeasure (k : ℝ)
    letI : IsProbabilityMeasure P := isProbabilityMeasure_expMeasure hk'
    let Q := P.map ENNReal.ofReal
    refine ⟨Q,Measure.isProbabilityMeasure_map ENNReal.measurable_ofReal.aemeasurable,?_⟩
    intro t
    have H : ENNReal.ofReal ⁻¹' {w : Mass | (t : Mass) < id w} = Ioi (t : ℝ) := by
      ext w
      change ((t : Mass) < ENNReal.ofReal w) ↔ (t : ℝ) < w
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg
    rw [show Q = _ from rfl, Measure.map_apply ENNReal.measurable_ofReal
      (measurableSet_lt measurable_const measurable_id), H, ← compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,
      ← ofReal_cdf,show P = _ from rfl, cdf_expMeasure_eq hk',if_pos t.coe_nonneg]
    have h : Real.exp (-((k : ℝ) * (t : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk'.le t.coe_nonneg))
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (sub_nonneg.mpr h)]
    congr 1
    ring
