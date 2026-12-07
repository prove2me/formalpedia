-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_laplace_representation_excludes_infinite_atom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:51:17.743728+00:00
-- url     : https://prove2.me/submissions/7e97cb66-983c-43f4-bc0a-86870576d096

import Theorems.hex_8f.hex_62.Thm_Kyprianou_Ch10_Grey_compensated_laplace_kernel_uniform_origin_bound
import Theorems.hex_86.hex_0d.Thm_Kyprianou_Ch10_Grey_continuous_compensated_laplace_kernel_extended
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] (ψ : ℝ → ℝ)
    (hψ : ContinuousWithinAt ψ (Ioi 0) 0)
    (hrep : ∀ q > 0,
      (∫ z, (if z = 0 then q*(q-1)/2 else if z = ⊤ then q-1 else
        (Real.exp (-(q*z.toReal)) - 1 + q * (1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂μ) =
      ψ q - ψ 0 + q * (ψ 0 - ψ 1)) :
    μ {⊤} = 0 := by
  let G (q : ℝ) (z : ℝ≥0∞) := if z = 0 then q*(q-1)/2 else if z = ⊤ then q-1 else
        (Real.exp (-(q*z.toReal)) - 1 + q * (1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2
  let H := ({⊤} : Set ℝ≥0∞).indicator (fun _ => (-1:ℝ))
  have hPt (z : ℝ≥0∞) : Tendsto (fun q => G q z) (𝓝[>] (0:ℝ)) (𝓝 (H z)) := by
    have hc : Continuous (fun q : ℝ => G q z) := by
      by_cases hz : z = 0
      · simp only [G, hz, if_true]
        fun_prop
      by_cases ht : z = ⊤
      · simp only [G, if_neg hz, if_pos ht]
        fun_prop
      · simp only [G, hz, ht, if_false]
        fun_prop
    have hh : G 0 z = H z := by
      by_cases hz : z = 0
      · simp [G,H,hz]
      by_cases ht : z = ⊤ <;> simp [G,H,hz,ht]
    rw [← hh]
    exact hc.continuousAt.continuousWithinAt.tendsto
  let B := 8+2/(1-Real.exp (-1:ℝ))^2
  have hb (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (z : ℝ≥0∞) : ‖G q z‖ ≤ B := by
    rw [Real.norm_eq_abs]
    have hB : 8 ≤ B := le_add_of_nonneg_right (by positivity)
    by_cases hz : z = 0
    · simp only [G,hz,if_true]
      have hN : q*(q-1)/2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hq1)) (by norm_num)
      rw [abs_of_nonpos hN]
      refine le_trans ?_ hB
      nlinarith [mul_le_mul_of_nonneg_left (show 1-q ≤ 1 by linarith) hq.le]
    by_cases ht : z = ⊤
    · simp only [G, if_neg hz, if_pos ht]
      rw [abs_of_nonpos (sub_nonpos.mpr hq1)]
      exact (by linarith : -(q-1) ≤ 8).trans hB
    · simpa only [G,hz,ht,if_false] using Kyprianou.Ch10.Grey.compensated_laplace_kernel_uniform_origin_bound
        q z.toReal hq hq1 (ENNReal.toReal_pos hz ht)
  have hc : Tendsto (fun q => ∫ z, G q z ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, H z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const _) 
      (Eventually.of_forall hPt)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with q hq
      exact (Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended q hq).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with q hq hq1
      exact Eventually.of_forall (hb q hq (show q < 1 from hq1).le)
  have ht : Tendsto (fun q => ∫ z, G q z ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h0 := hψ.tendsto
    have hI : Tendsto (fun q : ℝ => q) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hh := (h0.sub_const (ψ 0)).add (hI.mul_const (ψ 0 - ψ 1))
    have hh' : Tendsto (fun q : ℝ => ψ q - ψ 0 + q*(ψ 0 - ψ 1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [sub_self, zero_mul, zero_add] using hh
    apply hh'.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with q hq
    exact (hrep q hq).symm
  have hzero := tendsto_nhds_unique hc ht
  change (∫ z, ({⊤} : Set ℝ≥0∞).indicator (fun _ => (-1:ℝ)) z ∂μ) = 0 at hzero
  rw [integral_indicator (measurableSet_singleton _), setIntegral_const] at hzero
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by simpa [smul_eq_mul] using hzero)
