-- Prove2me | solution 1 for PositivityTheory.jumpWindows.UnitChartOperator.e_isUnit_gI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:59.453229+00:00
-- url     : https://prove2.me/submissions/11735bdf-1a62-4f44-a50a-b56e047ef20e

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
namespace PositivityTheory.jumpWindows.UnitChartOperator
theorem _root_.solution (g : GL (Fin a) (ι → ℂ)) : IsUnit (Matrix.of (gI g)) := by
  have : Matrix.of (gI g) = g.val := rfl
  rw [this]; exact g.isUnit
end PositivityTheory.jumpWindows.UnitChartOperator
