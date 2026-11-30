-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.e_gI_u_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:59:18.455744+00:00
-- url     : https://prove2.me/submissions/6d5ce444-3286-4384-8f6c-929113950940

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_97.hex_a3.Thm_PositivityTheory_jumpWindows_UnitChartOperator_gI_u
import Theorems.hex_c3.hex_4b.Thm_PositivityTheory_jumpWindows_UnitChartOperator_gI_u_inv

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
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution {u : V → GL (Fin a) (ι → ℂ)} {L : V →L[ℝ] LieI ι a}
    (hu : ∀ y, (u y).val = 1 + Matrix.of (L y)) (hu' : ∀ y, (u y)⁻¹.val = 1 - Matrix.of (L y)) (y : V) :
    ‖gI (u y)‖ ≤ (‖oneI ι a‖ + ‖L‖) * (1 + ‖y‖) ∧ ‖gI (u y)⁻¹‖ ≤ (‖oneI ι a‖ + ‖L‖) * (1 + ‖y‖) := by
  have h1 := L.le_opNorm y
  have h2 : ‖oneI ι a‖ + ‖L‖ * ‖y‖ ≤ (‖oneI ι a‖ + ‖L‖) * (1 + ‖y‖) := by
    nlinarith [norm_nonneg (oneI ι a), norm_nonneg L, norm_nonneg y]
  refine ⟨?_, ?_⟩
  · rw [gI_u hu]; exact (norm_add_le _ _).trans (by linarith)
  · rw [gI_u_inv hu']; exact (norm_sub_le _ _).trans (by linarith)
end PositivityTheory.jumpWindows.UnitChartOperator
