-- Prove2me | solution 1 for SquareMaximality.normalizedHull_bound_of_width_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:13.274808+00:00
-- url     : https://prove2.me/submissions/3a657f15-d3bf-4c0d-97a5-0329d6eda743

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Theorems.hex_6f.hex_37.Thm_SquareMaximality_IsRectHull_eq_rectangle_of_width_one
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_18.hex_17.Thm_SquareMaximality_tauRect_eq
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution
    (κ : ℝ) {S : Finset Point} {s : ℕ}
    (hHull : IsRectHull S 0 0 1 s)
    (hconn : (inducedGrid S).Connected) :
    Real.log (tau S : ℝ) - Real.log (tauRect 1 s : ℝ)
      ≤ -κ * ((rectangle 0 0 1 s \ S).card : ℝ) := by
  rw [hHull.eq_rectangle_of_width_one hconn]
  simp [tauRect_eq]
end SquareMaximality
