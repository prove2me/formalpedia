-- Prove2me | solution 1 for DeGiorgi.integral_norm_rpow_neg_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:10.412447+00:00
-- url     : https://prove2.me/submissions/612dcb46-388c-4acb-a63f-af0e1d6c6e0c

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (1 - (d : ℝ)) ∂volume =
    ↑d * (volume (Metric.ball (0 : E) 1)).toReal * R := by
  let f : ℝ → ℝ := fun r => if 0 < r ∧ r < R then r ^ (1 - (d : ℝ)) else 0
  have hconv : ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ x : E, f (‖x‖) ∂volume := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    have hmeas0 : (volume : Measure E) {(0 : E)} = 0 := measure_singleton _
    have hae : ∀ᵐ x ∂(volume : Measure E), x ≠ (0 : E) :=
      compl_mem_ae_iff.mpr hmeas0
    filter_upwards [hae] with x hx
    simp only [f, indicator, Metric.mem_ball, dist_zero_right]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [and_iff_right hpos]
  have hrad : ∫ x : E, f (‖x‖) ∂volume =
      ↑(Module.finrank ℝ E) • (volume : Measure E).real (Metric.ball 0 1) •
        ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E - 1) • f y :=
    MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E)) f
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have h1d : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E - 1) • f y = R := by
    rw [hfin]
    have hsupp : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (d - 1) • f y =
        Set.indicator (Set.Ioo 0 R) (fun _ => (1 : ℝ)) y := by
      intro y hy
      have hy_pos : 0 < y := hy
      by_cases hlt : y < R
      · simp only [f, smul_eq_mul, Set.indicator, Set.mem_Ioo, hy_pos, hlt, true_and,
          if_true]
        rw [← Real.rpow_natCast y (d - 1),
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),
          ← Real.rpow_add hy_pos]
        norm_num
      · simp only [f, smul_eq_mul, Set.indicator, Set.mem_Ioo, hy_pos, hlt, true_and,
          if_false, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp]
    rw [setIntegral_indicator measurableSet_Ioo]
    rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ R - 0)]
    ring
  rw [hconv, hrad, h1d, hfin]
  simp [nsmul_eq_mul, Measure.real]
  ring
end DeGiorgi
