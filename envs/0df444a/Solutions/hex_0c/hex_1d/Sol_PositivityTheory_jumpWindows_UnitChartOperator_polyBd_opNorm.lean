-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.polyBd_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:00.470529+00:00
-- url     : https://prove2.me/submissions/d299f84e-8dba-4094-8df2-59c746fb777d

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator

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
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution (hρ : PolyBd ρ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ g : GL (Fin a) (ι → ℂ), ‖ρ g‖ ≤ C * (1 + ‖gI g‖ + ‖gI g⁻¹‖) ^ N := by
  obtain ⟨C, N, hC, h⟩ := hρ
  exact ⟨C, N, hC, fun g => ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC (pow_nonneg (by positivity) _)) (fun x => h g x)⟩
end PositivityTheory.jumpWindows.UnitChartOperator
