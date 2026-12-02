-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.integral_log_one_sub_cos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:09.413215+00:00
-- url     : https://prove2.me/submissions/cdda8efe-d98e-4cc4-9c10-e36ed248cd04

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution :
    (∫ φ in (0 : ℝ)..Real.pi, Real.log (1 - Real.cos φ)) =
      -Real.pi * Real.log 2 := by
  have hhalf : IntervalIntegrable
      (fun φ : ℝ => Real.log (Real.sin (φ / 2))) volume 0 Real.pi := by
    have h := (intervalIntegrable_log_sin
        (a := (0 : ℝ)) (b := Real.pi / 2)).comp_mul_left
          (c := (2 : ℝ)⁻¹)
    have hzero : (0 : ℝ) / (2 : ℝ)⁻¹ = 0 := by norm_num
    have hpi : (Real.pi / 2) / (2 : ℝ)⁻¹ = Real.pi := by
      field_simp
    rw [hzero, hpi] at h
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_comm] using h
  calc
    (∫ φ in (0 : ℝ)..Real.pi, Real.log (1 - Real.cos φ)) =
        ∫ φ in (0 : ℝ)..Real.pi,
          (Real.log 2 + 2 * Real.log (Real.sin (φ / 2))) := by
      apply intervalIntegral.integral_congr_codiscreteWithin
      apply Filter.codiscreteWithin_mono
        (by tauto : Ι (0 : ℝ) Real.pi ⊆ Set.univ)
      have hanalytic : AnalyticOnNhd ℝ
          (fun φ : ℝ => Real.sin (φ / 2)) Set.univ :=
        fun _ _ => by fun_prop
      have hnonzero := hanalytic.preimage_zero_mem_codiscrete
        (x := Real.pi)
      have hpi : Real.sin (Real.pi / 2) ≠ 0 := by norm_num
      specialize hnonzero hpi
      filter_upwards [hnonzero] with φ hφ
      simp only [Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_singleton_iff] at hφ
      have htrig : 1 - Real.cos φ =
          2 * Real.sin (φ / 2) ^ 2 := by
        calc
          1 - Real.cos φ = 1 - Real.cos (2 * (φ / 2)) := by ring_nf
          _ = 2 * Real.sin (φ / 2) ^ 2 := by
            rw [Real.cos_two_mul]
            nlinarith [Real.sin_sq (φ / 2)]
      rw [htrig, Real.log_mul two_ne_zero (pow_ne_zero 2 hφ),
        Real.log_pow]
      norm_num
    _ = Real.pi * Real.log 2 +
        2 * (∫ φ in (0 : ℝ)..Real.pi,
          Real.log (Real.sin (φ / 2))) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hhalf.const_mul 2), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
    _ = -Real.pi * Real.log 2 := by
      rw [intervalIntegral.integral_comp_div
        (fun φ : ℝ => Real.log (Real.sin φ)) two_ne_zero,
        zero_div, integral_log_sin_zero_pi_div_two]
      simp only [smul_eq_mul]
      ring
end SquareMaximality.Rectangle.SharpTrapezoid
