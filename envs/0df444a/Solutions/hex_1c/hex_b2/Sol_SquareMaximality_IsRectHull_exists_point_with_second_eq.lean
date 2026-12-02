-- Prove2me | solution 1 for SquareMaximality.IsRectHull.exists_point_with_second_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:52.421575+00:00
-- url     : https://prove2.me/submissions/9d0fe446-3d1f-480b-987e-4e80990e61bf

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Theorems.hex_00.hex_89.Thm_SquareMaximality_walk_exists_second_eq_of_le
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
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {r s : ℕ}
    (hHull : IsRectHull S 0 0 r s)
    (hconn : (inducedGrid S).Connected)
    {y : ℤ} (hy0 : 0 ≤ y) (hys : y < s) :
    ∃ p ∈ S, p.2 = y := by
  obtain ⟨bottom, hbottomS, hbottomY⟩ := hHull.2.2.2.2.2.1
  obtain ⟨top, htopS, htopY⟩ := hHull.2.2.2.2.2.2
  let u : {q : Point // q ∈ S} := ⟨bottom, hbottomS⟩
  let v : {q : Point // q ∈ S} := ⟨top, htopS⟩
  obtain ⟨w⟩ := hconn u v
  have hu : u.1.2 ≤ y := by simpa [u, hbottomY] using hy0
  have hv : y ≤ v.1.2 := by
    simp only [v, htopY]
    omega
  obtain ⟨p, _hpSupport, hpY⟩ := walk_exists_second_eq_of_le w y hu hv
  exact ⟨p.1, p.2, hpY⟩
end IsRectHull
end SquareMaximality
