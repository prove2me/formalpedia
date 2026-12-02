-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.sqrt_arcsin_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:02.814016+00:00
-- url     : https://prove2.me/submissions/6c2c2828-d95c-4483-9ec6-bd375961d60f

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution (u θ : ℝ) :
    Real.sqrt (1 + u ^ 2) *
        Real.sqrt (1 - (u * Real.cos θ / Real.sqrt (1 + u ^ 2)) ^ 2) =
      Real.sqrt (1 + (u * Real.sin θ) ^ 2) := by
  let A : ℝ := Real.sqrt (1 + u ^ 2)
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hAsq : A ^ 2 = 1 + u ^ 2 := by
    dsimp only [A]
    exact Real.sq_sqrt (by positivity)
  have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hnum : (u * Real.cos θ) ^ 2 ≤ A ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_left hcos (sq_nonneg u)
    rw [hAsq]
    nlinarith [hprod]
  have hinner : 0 ≤ 1 - (u * Real.cos θ / A) ^ 2 := by
    rw [sub_nonneg, div_pow]
    exact (div_le_one (sq_pos_of_pos hApos)).2 hnum
  have hsquares :
      (A * Real.sqrt (1 - (u * Real.cos θ / A) ^ 2)) ^ 2 =
        Real.sqrt (1 + (u * Real.sin θ) ^ 2) ^ 2 := by
    have htrig : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq θ]
    calc
      (A * Real.sqrt (1 - (u * Real.cos θ / A) ^ 2)) ^ 2 =
          A ^ 2 * (1 - (u * Real.cos θ / A) ^ 2) := by
            rw [mul_pow, Real.sq_sqrt hinner]
      _ = A ^ 2 - (u * Real.cos θ) ^ 2 := by
            field_simp [ne_of_gt hApos]
      _ = 1 + (u * Real.sin θ) ^ 2 := by
            rw [hAsq]
            calc
              1 + u ^ 2 - (u * Real.cos θ) ^ 2 =
                  1 + u ^ 2 * (1 - Real.cos θ ^ 2) := by ring
              _ = 1 + (u * Real.sin θ) ^ 2 := by rw [htrig]; ring
      _ = Real.sqrt (1 + (u * Real.sin θ) ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
  have hleft : 0 ≤ A * Real.sqrt (1 - (u * Real.cos θ / A) ^ 2) :=
    mul_nonneg hApos.le (Real.sqrt_nonneg _)
  have hright : 0 ≤ Real.sqrt (1 + (u * Real.sin θ) ^ 2) := Real.sqrt_nonneg _
  change A * Real.sqrt (1 - (u * Real.cos θ / A) ^ 2) = _
  nlinarith
end SquareMaximality.Rectangle.Entropy
