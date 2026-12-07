-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_continuous_at_zero_parameter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T09:48:31.966283+00:00
-- url     : https://prove2.me/submissions/eee02157-c1fe-4964-bf54-7b63d60c05e9

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem realLaplaceKernel (θ : Time) (m : Mass) :
    expNegMass θ m ≤ 1 := by
  unfold expNegMass
  split
  · exact zero_le_one
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))

private theorem continuousKernel (m : Mass) :
    Continuous (fun θ : Time => expNegMass θ m) := by
  by_cases h : m = ⊤
  · simpa only [expNegMass, h, if_true] using (continuous_const : Continuous (fun _ : Time => (0 : Mass)))
  · simp only [expNegMass,if_neg h]
    exact ENNReal.continuous_ofReal.comp (by fun_prop)

private theorem measurableRightKernel (θ : Time) :
    Measurable (expNegMass θ) := by
  unfold expNegMass
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)

/-- The actual parameter-zero Laplace transform is continuous in the
parameter, even when the state is infinite and the kernel there is zero. -/
private theorem unitLaplace_cont {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) :
    Tendsto (laplace Y 1 t) (nhds (0 : Time)) (nhds (laplace Y 1 t 0)) := by
  letI : IsProbabilityMeasure (Y.law 1) := Y.probability 1
  exact tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
    (Eventually.of_forall fun θ => (measurableRightKernel θ).comp (Y.measurable_coordinate t))
    (Eventually.of_forall fun θ => Eventually.of_forall fun w => realLaplaceKernel θ (Y.process t w))
    (by simp) (Eventually.of_forall fun w => (continuousKernel (Y.process t w)).continuousAt)

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hl : ∀ (x t θ : Time), laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (t : Time) :
    Tendsto (u (t : ℝ)) (nhds (0 : Time)) (nhds (u (t : ℝ) 0)) := by
  have hh (θ : Time) : laplace Y 1 t θ = ENNReal.ofReal (Real.exp (-u (t : ℝ) θ)) := by
    rw [hl]
    simp [expNegMass, Real.coe_toNNReal _ ((hu.2 _ t.coe_nonneg θ).1)]
  have h : Tendsto (fun θ : Time => ENNReal.ofReal (Real.exp (-u (t : ℝ) θ)))
      (nhds (0 : Time)) (nhds (ENNReal.ofReal (Real.exp (-u (t : ℝ) 0)))) := by
    rw [← hh 0]
    convert unitLaplace_cont Y t using 1
    funext θ
    exact (hh θ).symm
  let a := Real.exp (-u (t : ℝ) 0)
  have ha : 0 < a := Real.exp_pos _
  have h₁ : Tendsto (fun θ : Time => Real.exp (-u (t : ℝ) θ)) (nhds (0 : Time)) (nhds a) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp h
  have h₂ := (Real.continuousAt_log ha.ne').tendsto.comp h₁
  simpa [Function.comp_def, a] using h₂.neg
