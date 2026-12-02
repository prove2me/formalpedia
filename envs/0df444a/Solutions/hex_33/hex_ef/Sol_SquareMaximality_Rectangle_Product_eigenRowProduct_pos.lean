-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.eigenRowProduct_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:04:56.861682+00:00
-- url     : https://prove2.me/submissions/8582ef2a-152a-49b5-a4eb-21c5d46072d2

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_2a.hex_ec.Thm_SquareMaximality_Rectangle_Product_kernel_pos_of_mem_Ico
import Theorems.hex_c0.hex_ab.Thm_SquareMaximality_Rectangle_Product_eigenRowProduct_eq_hyperbolic
import Theorems.hex_bc.hex_42.Thm_SquareMaximality_Rectangle_Product_tanh_half_pos

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {a t j : ℕ} (ha : 0 < a) (ht : 0 < t)
    (hj : j ∈ Finset.Ico 1 a) :
    0 < eigenRowProduct a t j := by
  have hz := kernel_pos_of_mem_Ico ha hj
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  rw [eigenRowProduct_eq_hyperbolic ht]
  exact mul_pos
    (mul_pos (by norm_num)
      (Real.sinh_pos_iff.mpr (mul_pos htR hz)))
    (tanh_half_pos hz)
end SquareMaximality.Rectangle.Product
