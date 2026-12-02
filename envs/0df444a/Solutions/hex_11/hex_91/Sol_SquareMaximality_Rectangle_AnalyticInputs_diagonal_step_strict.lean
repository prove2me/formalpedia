-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.diagonal_step_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:14.075598+00:00
-- url     : https://prove2.me/submissions/6391073f-9054-43a4-bcc3-8fbbe9263aae

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_b6.hex_5a.Thm_SquareMaximality_Rectangle_AnalyticInputs_log_increment
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_49.hex_71.Thm_SquareMaximality_tauRect_comm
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
theorem _root_.solution (h : AnalyticInputs κ) {a : ℕ} (ha : 0 < a) :
    Real.log (tauRect (a + 1) (a + 1) : ℝ) -
        Real.log (tauRect a a : ℝ) <
      (2 * (a : ℝ) + 1) * κ := by
  have h₁ := h.log_increment ha ha
  have h₂ := h.log_increment (by omega : 0 < a + 1) ha
  have hres₁ := h.residualInterval_lt_one_thirtysecond ha (le_refl a)
    (by omega : a < a + 1)
  simp [residualSum] at hres₁
  have hres₂ := h.secondDiagonalResidual_lt_quarter ha
  have heps₁ := h.epsilon_nonneg ha
  have heps₂ := h.epsilon_nonneg (by omega : 0 < a + 1)
  calc
    Real.log (tauRect (a + 1) (a + 1) : ℝ) -
        Real.log (tauRect a a : ℝ) =
      (Real.log (tauRect (a + 1) (a + 1) : ℝ) -
          Real.log (tauRect (a + 1) a : ℝ)) +
        (Real.log (tauRect a (a + 1) : ℝ) -
          Real.log (tauRect a a : ℝ)) := by
            rw [tauRect_comm (a + 1) a]
            ring
    _ = (h.C (a + 1) + h.residual (a + 1) a) +
          (h.C a + h.residual a a) := by rw [h₂, h₁]
    _ < (2 * (a : ℝ) + 1) * κ := by
      rw [h.cError (by omega : 0 < a + 1), h.cError ha]
      push_cast
      nlinarith [h.diagonalMargin]
end SquareMaximality.Rectangle.AnalyticInputs
