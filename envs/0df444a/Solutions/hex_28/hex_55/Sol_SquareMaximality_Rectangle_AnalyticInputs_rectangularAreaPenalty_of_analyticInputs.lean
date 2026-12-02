-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.rectangularAreaPenalty_of_analyticInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:04.289139+00:00
-- url     : https://prove2.me/submissions/b2fef4a2-aaac-463b-8e13-fd886acbe70d

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_0f.hex_60.Thm_SquareMaximality_Rectangle_AnalyticInputs_strictRectangularAreaPenalty_of_analyticInputs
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
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution
    (h : AnalyticInputs κ) : RectangularAreaPenalty κ := by
  intro n r s hn hr hs hrs harea
  by_cases heq : (r, s) = (n, n)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp [pow_two]
  · exact le_of_lt
      (h.strictRectangularAreaPenalty_of_analyticInputs hn hr hs hrs harea heq)
end SquareMaximality.Rectangle.AnalyticInputs
