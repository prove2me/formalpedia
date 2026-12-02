-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.cosh_sub_one_eq_sinh_mul_tanh_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:02:13.297006+00:00
-- url     : https://prove2.me/submissions/12b1589a-131f-4f63-ab67-0a7e4d8d4f7e

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution (z : ℝ) :
    Real.cosh z - 1 = Real.sinh z * Real.tanh (z / 2) := by
  have hz : z = 2 * (z / 2) := by ring
  rw [hz, Real.cosh_two_mul, Real.sinh_two_mul,
    Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (z / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [hc]
  nlinarith [Real.cosh_sq_sub_sinh_sq (z / 2)]
end SquareMaximality.Rectangle.Product
