-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.shifted_laplace_recovers_boundary_atom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:21:32.71298+00:00
-- url     : https://prove2.me/submissions/2a26f939-2b5a-49d1-b19f-b04f0ea465b8

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (P : Measure Mass) [IsFiniteMeasure P] (a : Time)
    (ha : ∀ᵐ z ∂P, (a : Mass) ≤ z) :
    Tendsto (fun q : Time => ENNReal.ofReal (Real.exp ((q : ℝ)*(a : ℝ))) * ∫⁻ z, expNegMass q z ∂P)
      atTop (nhds (P { (a : Mass) })) := by
  have hMeas (q : Time) : Measurable (expNegMass q) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hShift (q : Time) :
      (∫⁻ z, expNegMass q (z - (a : Mass)) ∂P) =
      ENNReal.ofReal (Real.exp ((q : ℝ)*(a : ℝ))) * ∫⁻ z, expNegMass q z ∂P := by
    rw [← lintegral_const_mul _ (hMeas q)]
    apply lintegral_congr_ae
    filter_upwards [ha] with z hz
    by_cases hT : z = ⊤
    · simp [hT,expNegMass]
    have hN : z - (a : Mass) ≠ ⊤ := ne_top_of_le_ne_top hT tsub_le_self
    simp only [expNegMass,hT,hN,if_false,ENNReal.toReal_sub_of_le hz hT,ENNReal.coe_toReal,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  have hk (m : Mass) : Tendsto (fun q : Time => expNegMass q m) atTop
      (nhds (if m = 0 then (1 : Mass) else 0)) := by
    by_cases hT : m = ⊤
    · simp [hT,expNegMass]
    by_cases hz : m = 0
    · simp [hz,expNegMass]
    have hc : Tendsto ((↑) : Time → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
    have H := Real.tendsto_exp_atBot.comp
      (hc.atTop_mul_const_of_neg (neg_lt_zero.mpr (ENNReal.toReal_pos hz hT)))
    simpa [expNegMass,hT,hz,Function.comp_def,mul_neg] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  let f : Mass → Mass := fun z => if z = (a : Mass) then 1 else 0
  have hL : Tendsto (fun q : Time => ∫⁻ z, expNegMass q (z - (a : Mass)) ∂P) atTop
      (nhds (∫⁻ z, f z ∂P)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
    · exact Eventually.of_forall fun q => (hMeas q).comp (measurable_id.sub measurable_const)
    · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
      unfold expNegMass
      split
      · exact zero_le_one
      · rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg)))
    · exact (by simpa using measure_ne_top P univ)
    · filter_upwards [ha] with z hz
      have hEq : z - (a : Mass) = 0 ↔ z = (a : Mass) :=
        tsub_eq_zero_iff_le.trans ⟨fun h => le_antisymm h hz,fun h => h.le⟩
      simpa [f,hEq] using hk (z - (a : Mass))
  have hf : f = ({(a : Mass)} : Set Mass).indicator (1 : Mass → Mass) := by
    funext z
    by_cases hz : z = (a : Mass) <;> simp [f,hz]
  rw [hf,lintegral_indicator_one (measurableSet_singleton _)] at hL
  simpa only [hShift] using hL
