-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.exponential_clock_observation_numerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:07:51.256581+00:00
-- url     : https://prove2.me/submissions/b5d0cd75-5c9d-41e2-8ed0-43888d06e8c8

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (expClockProduct)

private theorem section_probability (q : Time) (hq : 0 < q) (s : Mass) :
    expMeasure (q : ℝ) {r : ℝ | (Real.toNNReal r : Mass) < s} = 1 - expNegMass q s := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hq'
  by_cases hs : s = ⊤
  · subst s
    simp [expNegMass, ENNReal.coe_lt_top]
  by_cases hz : s = 0
  · subst s
    simp [expNegMass]
  let d : Time := s.toNNReal
  have hd : (d : Mass) = s := ENNReal.coe_toNNReal hs
  have hd0 : 0 < d := by
    exact ENNReal.coe_pos.mp (by rw [hd]; exact pos_iff_ne_zero.mpr hz)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hset : {r : ℝ | (Real.toNNReal r : Mass) < s} = Iio (d : ℝ) := by
    ext r
    rw [← hd]
    simp only [mem_ofPred_eq, mem_Iio, ENNReal.coe_lt_coe]
    by_cases hr : 0 ≤ r
    · exact Real.toNNReal_lt_iff_lt_coe hr
    · simp [Real.toNNReal_of_nonpos (le_of_not_ge hr),hd0,(lt_of_not_ge hr).trans hdR]
  have hn : expMeasure (q : ℝ) {(d : ℝ)} = 0 := by
    rw [expMeasure,gammaMeasure,withDensity_apply _ (measurableSet_singleton _)]
    simp
  rw [hset, measure_congr (Iio_ae_eq_Iic' hn)]
  have h := cdf_expMeasure_eq hq' (d : ℝ)
  rw [cdf_eq_real, if_pos hdR.le] at h
  have hC : expMeasure (q : ℝ) (Iic (d : ℝ)) =
      ENNReal.ofReal (1 - Real.exp (-((q : ℝ) * (d : ℝ)))) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal h
  have hE : Real.exp (-((q : ℝ) * (d : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg hdR.le))
  rw [hC, expNegMass, if_neg hs, ← hd, ENNReal.coe_toReal]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_sub 1 (Real.exp_pos (-((q : ℝ) * (d : ℝ)))).le


private theorem exp_kernel_antitone (q : Time) : Antitone (expNegMass q) := by
  intro a b hab
  by_cases hb : b = ⊤
  · simp [expNegMass,hb]
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  simp only [expNegMass,ha,hb,if_false]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hb hab) q.coe_nonneg)))

private theorem cutoff_section (q t : Time) (hq : 0 < q) (s : Mass) :
    expMeasure (q : ℝ) {r : ℝ | (t : ℝ) < r ∧ (Real.toNNReal r : Mass) < s} =
      expNegMass q (t : Mass) - expNegMass q s := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hq'
  by_cases h : (t : Mass) < s
  · let S := {r : ℝ | (Real.toNNReal r : Mass) < s}
    have hsub : Iic (t : ℝ) ⊆ S := by
      intro r hr
      have hrt : Real.toNNReal r ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr
      exact (ENNReal.coe_le_coe.mpr hrt).trans_lt h
    have hS : {r : ℝ | (t : ℝ) < r ∧ (Real.toNNReal r : Mass) < s} = S \ Iic (t : ℝ) := by
      ext r
      simp [S, and_comm]
    have hc := cdf_expMeasure_eq hq' (t : ℝ)
    rw [cdf_eq_real,if_pos t.coe_nonneg] at hc
    have hc' : expMeasure (q : ℝ) (Iic (t : ℝ)) = 1 - expNegMass q (t : Mass) := by
      have hc'' := congrArg ENNReal.ofReal hc
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),expNegMass,
        ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,
        ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one] using hc''
    rw [hS,measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      show expMeasure (q : ℝ) S = 1 - expNegMass q s from section_probability q hq s, hc']
    apply ENNReal.sub_sub_sub_cancel_left ENNReal.one_ne_top
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg q.coe_nonneg t.coe_nonneg)))
  · have hS : {r : ℝ | (t : ℝ) < r ∧ (Real.toNNReal r : Mass) < s} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨hr,hτ⟩
      have hrt : t < Real.toNNReal r := Real.lt_toNNReal_iff_coe_lt.mpr hr
      exact h ((ENNReal.coe_lt_coe.mpr hrt).trans hτ)
    rw [hS,measure_empty,tsub_eq_zero_of_le (exp_kernel_antitone q (le_of_not_gt h))]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ : Ω → Mass) (hτ : Measurable τ) (q t : Time) (hq : 0 < q)
    (A : Set Ω) (hA : MeasurableSet A) :
    (expClockProduct μ q)
      {p : Ω × ℝ | p.1 ∈ A ∧ (t : ℝ) < p.2 ∧ (Real.toNNReal p.2 : Mass) < τ p.1} =
      ∫⁻ w in A, expNegMass q (t : Mass) - expNegMass q (τ w) ∂μ := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure (expMeasure (q : ℝ)) := isProbabilityMeasure_expMeasure hq'
  have hτS : MeasurableSet {p : Ω × ℝ | (Real.toNNReal p.2 : Mass) < τ p.1} :=
    measurableSet_lt (ENNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp measurable_snd)) (hτ.comp measurable_fst)
  have hS : MeasurableSet {p : Ω × ℝ | p.1 ∈ A ∧ (t : ℝ) < p.2 ∧ (Real.toNNReal p.2 : Mass) < τ p.1} :=
    (measurable_fst hA).inter ((measurableSet_lt measurable_const measurable_snd).inter hτS)
  rw [expClockProduct, Measure.prod_apply hS,← lintegral_indicator hA]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
    simpa only [preimage_setOf_eq, hw,true_and] using cutoff_section q t hq (τ w)
  · rw [indicator_of_notMem hw]
    simp [hw]
