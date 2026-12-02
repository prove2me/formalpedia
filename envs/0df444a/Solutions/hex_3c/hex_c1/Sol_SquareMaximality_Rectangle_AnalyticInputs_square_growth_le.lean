-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.square_growth_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:11.788775+00:00
-- url     : https://prove2.me/submissions/4df3a351-bfb4-4297-91f0-b28ece387812

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_11.hex_91.Thm_SquareMaximality_Rectangle_AnalyticInputs_diagonal_step_strict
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
theorem _root_.solution (h : AnalyticInputs κ) {n r : ℕ} (hn : 0 < n) (hnr : n ≤ r) :
    Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ) ≤
      κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
  induction r, hnr using Nat.le_induction with
  | base => simp
  | succ r hnr ih =>
      have hr : 0 < r := lt_of_lt_of_le hn hnr
      have hstep := h.diagonal_step_strict hr
      calc
        Real.log (tauRect (r + 1) (r + 1) : ℝ) -
            Real.log (tauRect n n : ℝ) =
          (Real.log (tauRect (r + 1) (r + 1) : ℝ) -
              Real.log (tauRect r r : ℝ)) +
            (Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ)) := by ring
        _ ≤ (2 * (r : ℝ) + 1) * κ +
              κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) :=
                add_le_add (le_of_lt hstep) ih
        _ = κ * (((r + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
              push_cast
              ring
end SquareMaximality.Rectangle.AnalyticInputs
