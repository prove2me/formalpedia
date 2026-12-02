-- Prove2me | solution 1 for SquareMaximality.standardRectangle_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:59.84102+00:00
-- url     : https://prove2.me/submissions/2488406e-430c-4f43-97d0-c6774c192b43

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (inducedGrid (rectangle 0 0 r s)).Connected := by
  have hrPath : (pathGraph r).Connected := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    simpa [Nat.succ_eq_add_one] using pathGraph_connected k
  have hsPath : (pathGraph s).Connected := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
    simpa [Nat.succ_eq_add_one] using pathGraph_connected k
  exact (standardRectangleGridIso r s).connected_iff.mpr
    (hrPath.boxProd hsPath)
end SquareMaximality
