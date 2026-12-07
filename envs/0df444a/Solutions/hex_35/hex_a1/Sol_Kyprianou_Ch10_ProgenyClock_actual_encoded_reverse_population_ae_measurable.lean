-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.actual_encoded_reverse_population_ae_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:34:45.853702+00:00
-- url     : https://prove2.me/submissions/04d99cd9-ab5b-4a8d-ac16-c8da2a88e0a3

import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_d6.hex_c4.Thm_Kyprianou_Ch10_LampertiRepair_joint_population_and_inverse_versions_give_joint_reverse_population
import Theorems.hex_6a.hex_2a.Thm_Kyprianou_Ch10_LampertiRepair_joint_reverse_occupation_inverse_version
import Theorems.hex_a8.hex_1e.Thm_Kyprianou_Ch10_LampertiRepair_original_population_occupation_inverse_is_a_common_stopping_family
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_df.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_occupation_tails_after_endpoint

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem readout_at_actual_reverse_occupation_inverse {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (hAbs : ∀ a b : Time, a ≤ b → Y.process a w = 0 → Y.process b w = 0)
    (t : Time) :
    let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
    let U := if a = ⊤ then 0 else Y.process a.toNNReal w
    lampertiReverse Y w t = if U = 0 ∨ U = ⊤ then none else some U.toReal := by
  let A := Clock.occupation Y.process w
  let a := Clock.inverse A (t : Mass)
  by_cases h : a = ⊤
  · simp [lampertiReverse,a,A,h]
  · have hA : A a.toNNReal ≤ (t : Mass) :=
      Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse
        Y.process w _ _ (by rw [ENNReal.coe_toNNReal h])
    have hn : Y.process a.toNNReal w ≠ 0 := by
      intro hz
      have hw : ∀ s ≥ a.toNNReal, Y.process s w = Y.process a.toNNReal w := by
        intro s hs
        rw [hAbs _ _ hs hz,hz]
      have hFlat := (Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint
        Y.process w a.toNNReal hw).1 hz
      have hBound (s : Time) : A s ≤ (t : Mass) := by
        by_cases hs : s ≤ a.toNNReal
        · exact (lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs))).trans hA
        · exact (hFlat s (le_of_not_ge hs)).trans_le hA
      have he : {v : Mass | v ≠ ⊤ ∧ (t : Mass) < A v.toNNReal} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hv => hv.2.not_ge (hBound _)
      exact h (by change sInf {v : Mass | v ≠ ⊤ ∧ (t : Mass) < A v.toNNReal} = ⊤; rw [he,sInf_empty])
    change (if a = ⊤ then none else if Y.process a.toNNReal w = ⊤ then none
      else some (Y.process a.toNNReal w).toReal) =
      let u := if a = ⊤ then 0 else Y.process a.toNNReal w
      if u = 0 ∨ u = ⊤ then none else some u.toReal
    simp only [h,if_false,hn,false_or]

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    AEMeasurable (fun w t => encodeKilled (lampertiReverse Y w t)) (Y.law x) := by
  let P := Y.law x
  let A (w : Ω) := Clock.occupation Y.process w
  obtain ⟨F,θ,_,hθ,_,hθEq⟩ := Kyprianou.Ch10.LampertiRepair.original_population_occupation_inverse_is_a_common_stopping_family Y hY x
  obtain ⟨Y₁,hY₁,hY₁eq⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  have hθm (r : Mass) : Measurable (θ r) := by
    apply measurable_of_Iio
    intro b
    by_cases h : b = ⊤
    · have he : θ r ⁻¹' Iio b = ⋃ n : ℕ, {w | θ r w ≤ (↑(n : Time) : Mass)} := by
        ext w
        rw [h,mem_iUnion]
        change θ r w < ⊤ ↔ _
        constructor
        · intro H
          obtain ⟨n,hn⟩ := exists_nat_ge (θ r w).toNNReal
          refine ⟨n,?_⟩
          change θ r w ≤ ((n : Time) : Mass)
          rw [← ENNReal.coe_toNNReal H.ne]
          exact ENNReal.coe_le_coe.mpr hn
        · rintro ⟨n,hn⟩
          exact hn.trans_lt ENNReal.coe_lt_top
      rw [he]
      exact MeasurableSet.iUnion (fun n => (F.rightCont.le n) _ ((hθ r).measurableSet_le n))
    · rw [← ENNReal.coe_toNNReal h]
      exact (F.rightCont.le b.toNNReal) _ ((hθ r).measurableSet_lt b.toNNReal)
  obtain ⟨θ₁,hθ₁,hθ₁eq⟩ := Kyprianou.Ch10.LampertiRepair.joint_reverse_occupation_inverse_version P A θ hθm hθEq
  obtain ⟨V,hV,hVe⟩ := Kyprianou.Ch10.LampertiRepair.joint_population_and_inverse_versions_give_joint_reverse_population
    P Y.process Y₁ hY₁ (hY₁eq x) θ₁ hθ₁ hθ₁eq
  let K (v : Time × Ω) := if V v = 0 ∨ V v = ⊤ then ((0,1) : ℝ × ℝ) else ((V v).toReal,0)
  have hK : Measurable K :=
    measurable_const.piecewise
      (((measurableSet_eq_fun hV measurable_const) : MeasurableSet {v | V v = 0}).union
        ((measurableSet_eq_fun hV measurable_const) : MeasurableSet {v | V v = ⊤}))
      (hV.ennreal_toReal.prodMk measurable_const)
  refine ⟨fun w t => K (t,w),measurable_pi_lambda _ (fun t => hK.comp (measurable_const.prodMk measurable_id)),?_⟩
  filter_upwards [hVe,hAbs] with w he ha
  funext t
  change encodeKilled (lampertiReverse Y w t) = K (t,w)
  have h := readout_at_actual_reverse_occupation_inverse Y w ha t
  change lampertiReverse Y w t = _ at h
  rw [h]
  let W := if Clock.inverse (A w) (t : Mass) = ⊤ then 0 else
    Y.process (Clock.inverse (A w) (t : Mass)).toNNReal w
  have hw : V (t,w) = W := he t
  change encodeKilled (if W = 0 ∨ W = ⊤ then none else some W.toReal) = K (t,w)
  simp only [K,hw]
  by_cases e : W = 0 ∨ W = ⊤ <;> simp only [e,if_true,if_false,encodeKilled]
