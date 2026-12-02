-- Prove2me | solution 1 for SquareMaximality.Rectangle.Kernel.kernel_strictMonoOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:57:13.889219+00:00
-- url     : https://prove2.me/submissions/67fcdbfe-58e6-4ba5-8465-98921139e73c

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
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
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete
namespace SquareMaximality.Rectangle.Kernel
theorem _root_.solution : StrictMonoOn kernel (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hxarg : Real.pi * x ∈ Icc (0 : ℝ) Real.pi := by
    constructor
    · exact mul_nonneg Real.pi_pos.le hx.1
    · simpa using mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
  have hyarg : Real.pi * y ∈ Icc (0 : ℝ) Real.pi := by
    constructor
    · exact mul_nonneg Real.pi_pos.le hy.1
    · simpa using mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le
  have harglt : 2 - Real.cos (Real.pi * x) <
      2 - Real.cos (Real.pi * y) := by
    have hcos := Real.strictAntiOn_cos hxarg hyarg
      (mul_lt_mul_of_pos_left hxy Real.pi_pos)
    linarith
  have hxpos : 0 < 2 - Real.cos (Real.pi * x) := by
    linarith [Real.cos_le_one (Real.pi * x)]
  have hypos : 0 < 2 - Real.cos (Real.pi * y) := by
    linarith [Real.cos_le_one (Real.pi * y)]
  exact (Real.arcosh_lt_arcosh hxpos hypos).2 harglt
end SquareMaximality.Rectangle.Kernel
