-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_branching_restricted_laplace_real
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:21:57.856961+00:00
-- url     : https://prove2.me/submissions/9f8ff5e7-1377-454f-8b87-62ee412ad211

import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x s t q : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A) :
    (∫ w in A, (expNegMass q (Y.process (s+t) w)).toReal ∂Y.law x) =
      ∫ w in A, (expNegMass (u (t:ℝ) q).toNNReal (Y.process s w)).toReal ∂Y.law x := by
  have actual_branching_past_laplace_from_cumulant
      {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
      (hB : HasBranching Y) (hM : HasPathMarkov Y)
      (u : ℝ → Time → ℝ)
      (hLap : ∀ (x t q : Time), laplace Y x t q =
        expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
      (x s t q : Time) (A : Set Ω)
      (hA : MeasurableSet[naturalPast Y s] A) :
      (∫⁻ w in A, expNegMass q (Y.process (s+t) w) ∂Y.law x) =
        ∫⁻ w in A, expNegMass (u (t:ℝ) q).toNNReal (Y.process s w) ∂Y.law x := by
    let e (r : Time) := expNegMass r
    have he (r : Time) : Measurable (e r) := by
      exact Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ENNReal.measurable_toReal).neg))
    let P := (Y.law x).restrict A
    have hK := Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t
    have hMark := Kyprianou.Ch10.Grey.population_markov_restricted_law Y hB hM x s t A hA
    have hOne (m : Mass) :
        ∫⁻ z, e q z ∂extendedTransition Y t m = e (u (t:ℝ) q).toNNReal m := by
      by_cases hm : m = ⊤
      · simp [hm,extendedTransition,e,expNegMass,lintegral_dirac]
      · rw [extendedTransition,if_neg hm,transition,lintegral_map (he q) (Y.measurable_coordinate t)]
        change laplace Y m.toNNReal t q = _
        rw [hLap,ENNReal.coe_toNNReal hm]
    change (∫⁻ w, e q (Y.process (s+t) w) ∂P) = _
    calc
      _ = ∫⁻ m, e q m ∂P.map (Y.process (s+t)) :=
        (lintegral_map (he q) (Y.measurable_coordinate _)).symm
      _ = ∫⁻ m, e q m ∂((P.map (Y.process s)).bind (extendedTransition Y t)) := by rw [hMark]
      _ = ∫⁻ m, (∫⁻ z, e q z ∂extendedTransition Y t m) ∂P.map (Y.process s) :=
        Measure.lintegral_bind hK.aemeasurable (he q).aemeasurable
      _ = ∫⁻ m, e (u (t:ℝ) q).toNNReal m ∂P.map (Y.process s) := by
        apply lintegral_congr
        exact hOne
      _ = _ := lintegral_map (he _) (Y.measurable_coordinate _)

  let P := (Y.law x).restrict A
  let r := (u (t:ℝ) q).toNNReal
  have hMeas (a : Time) : Measurable (expNegMass a) := by
    exact Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ENNReal.measurable_toReal).neg))
  have hFinite (a : Time) (z : Mass) : expNegMass a z ≠ ⊤ := by
    by_cases hz : z = ⊤
    · simp [expNegMass,hz]
    · simp [expNegMass,hz]
  have hEq := actual_branching_past_laplace_from_cumulant Y hB hM u hLap x s t q A hA
  change (∫⁻ w, expNegMass q (Y.process (s+t) w) ∂P) =
    (∫⁻ w, expNegMass r (Y.process s w) ∂P) at hEq
  have hR := congrArg ENNReal.toReal hEq
  rw [← integral_toReal (μ := P) (f := fun w => expNegMass q (Y.process (s+t) w))
      ((hMeas q).comp (Y.measurable_coordinate (s+t))).aemeasurable
      (Eventually.of_forall fun w => lt_top_iff_ne_top.mpr (hFinite q (Y.process (s+t) w))),
    ← integral_toReal (μ := P) (f := fun w => expNegMass r (Y.process s w)) ((hMeas r).comp (Y.measurable_coordinate s)).aemeasurable
      (Eventually.of_forall fun w => lt_top_iff_ne_top.mpr (hFinite r (Y.process s w)))] at hR
  exact hR
