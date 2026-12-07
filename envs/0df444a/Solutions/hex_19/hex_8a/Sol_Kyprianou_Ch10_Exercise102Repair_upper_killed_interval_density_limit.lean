-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.upper_killed_interval_density_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:04.381021+00:00
-- url     : https://prove2.me/submissions/38eefa80-28dc-4700-898a-c668dea132f4

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open Kyprianou.Ch08.StageB

theorem solution
    (W : ℝ → ℝ) (hW : Measurable W) (hWnon : ∀ y, 0 ≤ W y)
    (hWmono : MonotoneOn W (Ici 0))
    (x R : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R) (a : ℕ → ℝ)
    (ha : ∀ n, x ≤ a n) (hWa : ∀ n, 0 < W (a n))
    (hRatio : Tendsto (fun n : ℕ => W (a n - x) / W (a n)) atTop (𝓝 1))
    (B : Set ℝ) (hB : MeasurableSet B) :
    Tendsto
      (fun n => ∫⁻ y in B ∩ Icc (0 : ℝ) R,
        ENNReal.ofReal (killedIntervalDensity W (a n) (a n-x) (a n-y)))
      atTop
      (𝓝 (∫⁻ y in B ∩ Icc (0 : ℝ) R, ENNReal.ofReal (W y - W (y-x)))) := by
  have hA : MeasurableSet (B ∩ Icc (0 : ℝ) R) := hB.inter measurableSet_Icc
  have heq (n : ℕ) (y : ℝ) :
      killedIntervalDensity W (a n) (a n-x) (a n-y) =
        W (a n-x) / W (a n) * W y - W (y-x) := by
    unfold killedIntervalDensity
    rw [show a n - (a n - y) = y by ring, show a n - x - (a n - y) = y - x by ring]
    rw [mul_div_right_comm]
  simp_rw [heq]
  apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (W R))
  · intro n
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul hW).sub (hW.comp (measurable_id.sub_const _)))
  · intro n
    filter_upwards [ae_restrict_mem hA] with y hy
    apply ENNReal.ofReal_le_ofReal
    have hRatioLe : W (a n - x) / W (a n) ≤ 1 := by
      apply (div_le_one₀ (hWa n)).mpr
      exact hWmono (sub_nonneg.mpr (ha n)) (hx.trans (ha n)) (sub_le_self _ hx)
    calc
      _ ≤ W (a n - x) / W (a n) * W y := sub_le_self _ (hWnon _)
      _ ≤ 1 * W y := mul_le_mul_of_nonneg_right hRatioLe (hWnon y)
      _ = W y := one_mul _
      _ ≤ W R := hWmono hy.2.1 hR hy.2.2
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Measure.restrict_apply_univ]
      exact measure_ne_top_of_subset inter_subset_right (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top))
  · exact Eventually.of_forall fun y =>
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa only [one_mul] using (hRatio.mul_const (W y)).sub_const (W (y - x)))
