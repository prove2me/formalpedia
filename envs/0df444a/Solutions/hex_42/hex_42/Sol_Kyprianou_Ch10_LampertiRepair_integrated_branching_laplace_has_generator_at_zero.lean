-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.integrated_branching_laplace_has_generator_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T04:47:34.687201+00:00
-- url     : https://prove2.me/submissions/a2ef261c-cd40-40d2-9699-fc5bafc19e8f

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
    (μ : Measure Mass) [IsFiniteMeasure μ]
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (q : Time) (hq : 0 < q) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ m, (if m = ⊤ then 0 else Real.exp (-(u t q * m.toReal))) ∂μ)
      (∫ m, Mechanism.psi T q * (m.toReal * Real.exp (-((q : ℝ) * m.toReal))) ∂μ)
      (Ici (0:ℝ)) 0 := by
  have finite_mass_laplace_has_branching_generator
      (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
      (hu : Mechanism.HasCumulantODE u T) (q : Time) (m : Mass) :
      HasDerivWithinAt
        (fun t : ℝ => if m = ⊤ then 0 else Real.exp (-(u t q * m.toReal)))
        (Mechanism.psi T q * (m.toReal * Real.exp (-((q : ℝ) * m.toReal))))
        (Ici (0 : ℝ)) 0 := by
    by_cases hm : m = ⊤
    · simpa only [hm,if_true,ENNReal.toReal_top,zero_mul,mul_zero] using
        (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ))
    have hD := (hu.2 0 le_rfl q).2
    rw [hu.1 q,Real.toNNReal_coe] at hD
    have H := ((hD.mul_const m.toReal).neg).exp
    change HasDerivWithinAt (fun t => Real.exp (-(u t q * m.toReal)))
      (Real.exp (-(u 0 q * m.toReal)) * -(-Mechanism.psi T q * m.toReal)) _ _ at H
    rw [hu.1 q] at H
    simp only [if_neg hm]
    convert H using 1 <;> ring
  have laplace_kernel_uniform_in_mass_away_from_zero
      (d a b z : ℝ) (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) (hz : 0 ≤ z) :
      |Real.exp (-(b*z)) - Real.exp (-(a*z))| ≤ d⁻¹ * |b-a| := by
    let f := fun t : ℝ => Real.exp (-(t*z))
    have hD (t : ℝ) : HasDerivAt f (Real.exp (-(t*z)) * (-z)) t := by
      simpa [f] using (((hasDerivAt_id t).mul_const z).neg.exp)
    have hB (t : ℝ) (ht : t ∈ Ici d) : ‖deriv f t‖ ≤ d⁻¹ := by
      rw [(hD t).deriv,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _),abs_neg,abs_of_nonneg hz]
      have hdz : d*z ≤ t*z := mul_le_mul_of_nonneg_right ht hz
      have H := Real.mul_exp_neg_le_exp_neg_one (d*z)
      have hOne : Real.exp (-1:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      rw [← mul_one d⁻¹]
      apply (le_inv_mul_iff₀ hd).mpr
      calc
        d * (Real.exp (-(t*z)) * z) = d*z * Real.exp (-(t*z)) := by ring
        _ ≤ d*z * Real.exp (-(d*z)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hdz)) (mul_nonneg hd.le hz)
        _ ≤ 1 := H.trans hOne
    simpa only [f,Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hD t).differentiableAt) hB (convex_Ici d) ha hb

  let f (t : ℝ) (m : Mass) := if m = ⊤ then 0 else Real.exp (-(u t q * m.toReal))
  let g (t : ℝ) (m : Mass) := (f t m - f 0 m) / t
  let d : ℝ := (q : ℝ)/2
  have hd : 0 < d := half_pos (NNReal.coe_pos.mpr hq)
  have hdq : d < (q : ℝ) := half_lt_self (NNReal.coe_pos.mpr hq)
  have hDer := (hu.2 0 le_rfl q).2
  rw [hu.1 q,Real.toNNReal_coe] at hDer
  have hSet : Ici (0:ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne,ne_comm]
  have hSlope := hasDerivWithinAt_iff_tendsto_slope.mp hDer
  rw [hSet] at hSlope
  have huPos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), d < u t q := by
    have H := hDer.continuousWithinAt.eventually (lt_mem_nhds (show d < u 0 q by rw [hu.1]; exact hdq))
    exact H.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hSBound : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      |(u t q - (q : ℝ)) / t| < |Mechanism.psi T q| + 1 := by
    have hAbs := hSlope.abs.eventually (gt_mem_nhds (lt_add_one (|-Mechanism.psi T q|)))
    simpa [slope_def_field,hu.1] using hAbs
  have hf (t : ℝ) : Measurable (f t) :=
    Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
      (Real.continuous_exp.measurable.comp (measurable_const.mul ENNReal.measurable_toReal).neg)
  have hfInt (t : ℝ) (ht : 0 ≤ t) : Integrable (f t) μ := by
    apply Integrable.of_bound (hf t).aestronglyMeasurable 1
    filter_upwards with m
    by_cases hm : m = ⊤
    · simp [f,hm]
    · simp only [f,if_neg hm,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hu.2 t ht q).1 ENNReal.toReal_nonneg))
  have hg (t : ℝ) : Measurable (g t) := ((hf t).sub (hf 0)).div_const _
  have hPoint : ∀ᵐ m ∂μ, Tendsto (fun t => g t m) (𝓝[>] (0:ℝ))
      (𝓝 (Mechanism.psi T q * (m.toReal * Real.exp (-((q : ℝ)*m.toReal))))) := by
    filter_upwards with m
    have H := hasDerivWithinAt_iff_tendsto_slope.mp (finite_mass_laplace_has_branching_generator T u hu q m)
    rw [hSet] at H
    change Tendsto (slope (fun t => f t m) 0) _ _ at H
    convert H using 1
    funext t
    rw [slope_def_field, sub_zero]
  let B : ℝ := d⁻¹ * (|Mechanism.psi T q| + 1)
  have hBound : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ m ∂μ, ‖g t m‖ ≤ B := by
    filter_upwards [huPos,hSBound,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t hp hs ht
    filter_upwards with m
    by_cases hm : m = ⊤
    · simp only [g,f,hm,if_true,sub_self,zero_div,norm_zero,B]
      positivity
    · have hL := laplace_kernel_uniform_in_mass_away_from_zero d (q : ℝ) (u t q)
        m.toReal hd hdq.le hp.le ENNReal.toReal_nonneg
      have ht' : 0 < t := ht
      simp only [g,f,if_neg hm,hu.1,Real.norm_eq_abs,abs_div,abs_of_pos ht']
      calc
        _ ≤ (d⁻¹ * |u t q - (q : ℝ)|) / t := div_le_div_of_nonneg_right hL ht'.le
        _ = d⁻¹ * |(u t q - (q : ℝ)) / t| := by rw [abs_div,abs_of_pos ht',mul_div_assoc]
        _ ≤ B := mul_le_mul_of_nonneg_left hs.le (by positivity)
  have hLim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => B)
    (Eventually.of_forall fun t => (hg t).aestronglyMeasurable) hBound (integrable_const B) hPoint
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [hSet]
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
  have ht' : 0 < t := ht
  rw [slope_def_field,sub_zero]
  show (∫ m, g t m ∂μ) = _
  rw [show (fun m => g t m) = (fun m => (f t m - f 0 m) / t) from rfl,
    integral_div,integral_sub (hfInt t ht'.le) (hfInt 0 le_rfl)]
