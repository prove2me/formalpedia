-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.kernel_pos_of_mem_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:01:45.834152+00:00
-- url     : https://prove2.me/submissions/24d3f406-844b-4e48-bf9d-d9568e38e40c

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_76.hex_54.Thm_SquareMaximality_Rectangle_AnalyticInputs_alpha_pos


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {a j : ℕ} (ha : 0 < a)
    (hj : j ∈ Finset.Ico 1 a) :
    0 < kernel ((j : ℝ) / (a : ℝ)) := by
  rw [Finset.mem_Ico] at hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj.1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hratio : (0 : ℝ) < (j : ℝ) / (a : ℝ) := div_pos hjR haR
  exact lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) Concrete.alpha_pos) hratio)
    (Kernel.kernel_chord_lower ha hj.1 hj.2)
end SquareMaximality.Rectangle.Product
