-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.branching_mechanism_quadratic_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:26:00.657583+00:00
-- url     : https://prove2.me/submissions/a9bd5fbe-d8ae-4fab-ae37-1ec929547c86

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

private theorem exp_neg_remainder_quadratic (z : ℝ) (hz : 0 ≤ z) :
    Real.exp (-z) - 1 + z ≤ z ^ 2 / 2 := by
  let f (z : ℝ) := z ^ 2 / 2 - Real.exp (-z) + 1 - z
  have hD (r : ℝ) : HasDerivAt f (2 * r ^ 1 / 2 - Real.exp (-r) * (-1) - 1) r := by
    have H := (((((hasDerivAt_id r).pow 2).div_const 2).sub (((hasDerivAt_id r).neg).exp)).add_const 1).sub (hasDerivAt_id r)
    convert H using 1 <;> first | rfl | (funext x; simp [f,pow_two,Pi.sub_apply,Pi.neg_apply]) | simp [Pi.neg_apply]
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun r _ => (hD r).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun r _ => (hD r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hD r).deriv]
      have h := Real.add_one_le_exp (-r)
      nlinarith
  have H := hm (show (0:ℝ) ∈ Ici 0 by simp) hz hz
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at H
  dsimp [f] at H
  linarith

theorem solution (T : Mechanism.Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Time, Mechanism.psi T q ≤ C * (1 + (q : ℝ)^2) := by
  let w (z : Time) : Mass := min (1 : Mass) ((z : Mass)^2)
  have hw : Measurable w := measurable_const.min (ENNReal.continuous_coe.measurable.pow_const 2)
  have hi : Integrable (fun z => (w z).toReal) T.jumps :=
    integrable_toReal_of_lintegral_ne_top hw.aemeasurable T.second_order_integrable.ne
  let J := ∫ z : Time, (w z).toReal ∂T.jumps
  have hJ : 0 ≤ J := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
  refine ⟨|T.drift| + (T.gaussianVariance : ℝ) + J, by positivity, ?_⟩
  intro q
  let B : ℝ := 1 + (q : ℝ)^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [sq_nonneg (q : ℝ)]
  have hPoint (z : Time) : ‖Mechanism.jumpIntegrand q z‖ ≤ B * (w z).toReal := by
    have hqz : 0 ≤ (q : ℝ) * (z : ℝ) := by positivity
    have hExpTop := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hqz)
    have hExpBot := Real.exp_pos (-((q : ℝ) * (z : ℝ)))
    by_cases hz : z < 1
    · have hsmall : (z : Mass)^2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left' (show (z : Mass) ≤ 1 from mod_cast hz.le) 2
      have hw' : (w z).toReal = (z : ℝ)^2 := by
        simp only [w,min_eq_right hsmall,ENNReal.toReal_pow,ENNReal.coe_toReal]
      have hf : 0 ≤ Mechanism.jumpIntegrand q z := by
        simp only [Mechanism.jumpIntegrand,hz,if_pos,neg_mul]
        linarith [Real.add_one_le_exp (-((q : ℝ)*(z : ℝ)))]
      rw [Real.norm_eq_abs,abs_of_nonneg hf,hw']
      simp only [Mechanism.jumpIntegrand,hz,if_pos,neg_mul]
      calc
        _ ≤ ((q : ℝ)*(z : ℝ))^2 / 2 := exp_neg_remainder_quadratic _ hqz
        _ ≤ B * (z : ℝ)^2 := by dsimp [B]; nlinarith [sq_nonneg ((q : ℝ)*(z : ℝ))]
    · have hlarge : (1 : Mass) ≤ (z : Mass)^2 := by
        simpa only [one_pow] using pow_le_pow_left' (show (1 : Mass) ≤ z from mod_cast le_of_not_gt hz) 2
      rw [show (w z).toReal = 1 by simp [w,min_eq_left hlarge]]
      rw [Real.norm_eq_abs]
      simp only [Mechanism.jumpIntegrand,hz,if_false,add_zero,mul_one,neg_mul]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |Real.exp (-((q : ℝ)*(z : ℝ))) - 1| ≤ 1).trans hB1
  have hMeas : StronglyMeasurable (Mechanism.jumpIntegrand q) := by
    apply Measurable.stronglyMeasurable
    have H (z : Time) : Measurable (fun z : Time => if z < 1 then (q : ℝ) * (z : ℝ) else 0) :=
      Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
    exact ((show Measurable (fun z : Time => Real.exp (-(q : ℝ)*(z : ℝ))) by fun_prop).sub
      measurable_const).add (H 0)
  have hjI : Integrable (Mechanism.jumpIntegrand q) T.jumps :=
    (hi.const_mul B).mono' hMeas.aestronglyMeasurable (Eventually.of_forall hPoint)
  have hInt : (∫ z, Mechanism.jumpIntegrand q z ∂T.jumps) ≤ B * J := by
    rw [← integral_const_mul]
    exact integral_mono_ae hjI (hi.const_mul B) (Eventually.of_forall fun z =>
      (Real.le_norm_self _).trans (hPoint z))
  have hqB : (q : ℝ) ≤ B := by dsimp [B]; nlinarith [sq_nonneg ((q : ℝ)-1)]
  have hDrift : -T.drift * (q : ℝ) ≤ |T.drift| * B :=
    (mul_le_mul_of_nonneg_right (neg_le_abs _) q.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left hqB (abs_nonneg _))
  have hGauss : (T.gaussianVariance : ℝ) * (q : ℝ)^2 / 2 ≤ (T.gaussianVariance : ℝ) * B := by
    dsimp [B]
    have hg : 0 ≤ (T.gaussianVariance : ℝ) := NNReal.coe_nonneg _
    have hm := mul_nonneg hg (sq_nonneg (q : ℝ))
    linarith only [hm, hg]
  change Mechanism.psi T q ≤ (|T.drift| + (T.gaussianVariance : ℝ) + J) * B
  unfold Mechanism.psi
  linarith [NNReal.coe_nonneg T.killing]
