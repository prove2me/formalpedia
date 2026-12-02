-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.strictRectangularAreaPenalty_of_analyticInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:06.669311+00:00
-- url     : https://prove2.me/submissions/58e33d72-3d67-4b6f-8c39-dfef3ada461d

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_9c.hex_cf.Thm_SquareMaximality_Rectangle_AnalyticInputs_first_branch_strict
import Theorems.hex_4b.hex_03.Thm_SquareMaximality_Rectangle_AnalyticInputs_second_branch_strict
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
    (h : AnalyticInputs κ) : StrictRectangularAreaPenalty κ := by
  intro n r s hn hr hs hrs harea hne
  rcases le_total r n with hrn | hnr
  · have hns : n ≤ s := by
      by_contra hnot
      have hsn : s < n := Nat.lt_of_not_ge hnot
      have hrsn : r < n := lt_of_le_of_lt hrs hsn
      have hprod : r * s < n * n := by
        nlinarith
      exact (not_lt_of_ge harea) (by simpa [pow_two] using hprod)
    exact h.first_branch_strict hn hr hrn hns harea hne
  · exact h.second_branch_strict hn hnr hrs harea hne
end SquareMaximality.Rectangle.AnalyticInputs
