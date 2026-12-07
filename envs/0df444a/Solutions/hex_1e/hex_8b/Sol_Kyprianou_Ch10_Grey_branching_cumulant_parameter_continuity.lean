-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_cumulant_parameter_continuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:45.899982+00:00
-- url     : https://prove2.me/submissions/5b842f05-ad86-44c7-b2cb-751d3871e896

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


theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u) (t : Time) :
    Continuous (u t) ∧ Monotone (u t) := by
  letI := Y.probability 1
  have hUnit (θ : Time) : laplace Y 1 t θ = ENNReal.ofReal (Real.exp (-(u t θ : ℝ))) := by
    rw [hu]
    simp [expNegMass]
  constructor
  · rw [continuous_iff_continuousAt]
    intro θ
    have h : Tendsto (laplace Y 1 t) (nhds θ) (nhds (laplace Y 1 t θ)) :=
      tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
        (Eventually.of_forall fun q => (measurableRightKernel q).comp (Y.measurable_coordinate t))
        (Eventually.of_forall fun q => Eventually.of_forall fun w => realLaplaceKernel q (Y.process t w))
        (by simp) (Eventually.of_forall fun w => (continuousKernel (Y.process t w)).continuousAt)
    let G := fun z : Mass => Real.toNNReal (-Real.log z.toReal)
    have hG (q : Time) : G (laplace Y 1 t q) = u t q := by
      simp [G, hUnit, Real.exp_nonneg, Real.log_exp]
    have hC : ContinuousAt G (laplace Y 1 t θ) := by
      rw [hUnit]
      apply continuous_real_toNNReal.continuousAt.comp
      refine ((Real.continuousAt_log ?_).comp (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top)).neg
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact (Real.exp_pos _).ne'
    simpa only [ContinuousAt, Function.comp_def, hG] using hC.tendsto.comp h
  · intro a b hab
    have hp : laplace Y 1 t b ≤ laplace Y 1 t a := by
      apply lintegral_mono
      intro w
      change expNegMass b (Y.process t w) ≤ expNegMass a (Y.process t w)
      unfold expNegMass
      split
      · rfl
      · apply ENNReal.ofReal_le_ofReal
        exact Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hab) ENNReal.toReal_nonneg))
    rw [hUnit, hUnit] at hp
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.exp_le_exp, neg_le_neg_iff] at hr
    exact_mod_cast hr
