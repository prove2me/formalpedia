-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.zeroRowProduct_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:02:34.483519+00:00
-- url     : https://prove2.me/submissions/e9160e10-5598-4823-8463-f0f9e6fb4e97

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_78.hex_b5.Thm_SquareMaximality_Rectangle_Product_Chebyshev_eval_U_eq_cosine_product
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {t : ℕ} (ht : 0 < t) :
    zeroRowProduct t = (t : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hcheb := Chebyshev.eval_U_eq_cosine_product n (1 : ℝ)
  have hone := Polynomial.Chebyshev.U_eval_one (R := ℝ) (n : ℤ)
  have hprod :
      (∏ k ∈ Finset.range n,
          2 * (1 - Real.cos
            (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))) =
        2 ^ n * ∏ k ∈ Finset.range n,
          (1 - Real.cos
            (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
    rw [Finset.prod_mul_distrib]
    simp
  rw [zeroRowProduct]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  rw [hprod, ← hcheb, hone]
  push_cast
  rfl
end SquareMaximality.Rectangle.Product
