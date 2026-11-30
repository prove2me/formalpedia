-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.exists_inv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:04:27.517578+00:00
-- url     : https://prove2.me/submissions/58b2134e-6800-4c54-af0e-03cfc75042f5

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_fe.hex_48.Thm_PositivityTheory_jumpWindows_UnitChartOperator_a_hsgs
import Theorems.hex_c8.hex_3c.Thm_PositivityTheory_jumpWindows_UnitChartOperator_a_sup_le_op
import Theorems.hex_86.hex_70.Thm_PositivityTheory_jumpWindows_UnitChartOperator_a_op_le_sup
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ}
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution : ∃ ε > (0 : ℝ), ∃ B : ℝ, ∀ M ∈ Metric.ball (oneI ι a) ε,
    ∃ g : GL (Fin a) (ι → ℂ), gI g = M ∧ ‖gI g⁻¹‖ ≤ B := by
  refine ⟨1 / (2 * (a + 1)), by positivity, ‖(1 : Matrix (Fin a) (Fin a) (ι → ℂ))‖ - 1 + 2, fun M hM => ?_⟩
  have := a_hsgs (ι := ι) (a := a)
  set T : Matrix (Fin a) (Fin a) (ι → ℂ) := 1 - Matrix.of M with hT
  have hTs : (Matrix.of.symm T : LieI ι a) = oneI ι a - M := rfl
  have hd : ‖oneI ι a - M‖ < 1 / (2 * (a + 1)) := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hM; exact hM
  have hT1 : ‖T‖ ≤ 1 / 2 := by
    have h := a_op_le_sup T
    rw [hTs] at h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have : (a : ℝ) * ‖oneI ι a - M‖ ≤ a * (1 / (2 * (a + 1))) :=
      mul_le_mul_of_nonneg_left hd.le ha
    have h3 : (a : ℝ) * (1 / (2 * (a + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hTlt : ‖T‖ < 1 := by linarith
  refine ⟨Units.oneSub T hTlt, ?_, ?_⟩
  · show Matrix.of.symm (1 - T) = M
    rw [hT, sub_sub_cancel]; rfl
  · refine (a_sup_le_op _).trans ?_
    show ‖∑' n : ℕ, T ^ n‖ ≤ _
    refine (tsum_geometric_le_of_norm_lt_one T hTlt).trans ?_
    have : (1 - ‖T‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
end PositivityTheory.jumpWindows.UnitChartOperator
