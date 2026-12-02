-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.integral_catalanIntegralTerm_restrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:05.8796+00:00
-- url     : https://prove2.me/submissions/65782c90-3f01-4729-92ad-ba3cc9ab12f8

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_51.hex_e2.Thm_SquareMaximality_Rectangle_Entropy_integral_catalanIntegralTerm

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution (n : ℕ) :
    (∫ u, catalanIntegralTerm n u ∂(volume.restrict (Ioc (0 : ℝ) 1))) =
      (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_catalanIntegralTerm n
end SquareMaximality.Rectangle.Entropy
