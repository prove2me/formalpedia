-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.log_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:13.680457+00:00
-- url     : https://prove2.me/submissions/784d99db-b117-490a-947d-cdcb2e3512e1

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_b6.hex_5a.Thm_SquareMaximality_Rectangle_AnalyticInputs_log_increment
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
theorem _root_.solution {a t u : ℕ} (ha : 0 < a) (ht : 0 < t) (htu : t ≤ u) :
    Real.log (tauRect a u : ℝ) - Real.log (tauRect a t : ℝ) =
      ((u - t : ℕ) : ℝ) * h.C a + residualSum h.residual a t u := by
  induction u, htu using Nat.le_induction with
  | base => simp [residualSum]
  | succ u htu ih =>
      have hu : 0 < u := lt_of_lt_of_le ht htu
      calc
        Real.log (tauRect a (u + 1) : ℝ) - Real.log (tauRect a t : ℝ) =
            (Real.log (tauRect a (u + 1) : ℝ) - Real.log (tauRect a u : ℝ)) +
              (Real.log (tauRect a u : ℝ) - Real.log (tauRect a t : ℝ)) := by ring
        _ = (h.C a + h.residual a u) +
              (((u - t : ℕ) : ℝ) * h.C a + residualSum h.residual a t u) := by
              rw [h.log_increment ha hu, ih]
        _ = (((u + 1 - t : ℕ) : ℝ) * h.C a +
              residualSum h.residual a t (u + 1)) := by
              simp only [residualSum]
              rw [Finset.sum_Ico_succ_top htu]
              have : (u + 1 - t : ℕ) = (u - t) + 1 := by omega
              rw [this]
              push_cast
              ring
end SquareMaximality.Rectangle.AnalyticInputs
