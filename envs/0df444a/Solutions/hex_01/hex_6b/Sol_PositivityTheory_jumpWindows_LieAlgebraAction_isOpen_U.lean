-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LieAlgebraAction.isOpen_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:42.613553+00:00
-- url     : https://prove2.me/submissions/44856ee3-7ed7-4e63-a775-d6e90d326f06

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction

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
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace PositivityTheory.jumpWindows.LieAlgebraAction
theorem _root_.solution : IsOpen {M : LieI ι a | IsUnit (Matrix.of M)} := by
  have : {M : LieI ι a | IsUnit (Matrix.of M)} = (fun M : LieI ι a => (Matrix.of M).det) ⁻¹' {u | IsUnit u} := by
    ext M; exact Matrix.isUnit_iff_isUnit_det _
  rw [this]
  refine Units.isOpen.preimage (Continuous.matrix_det ?_)
  exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
end PositivityTheory.jumpWindows.LieAlgebraAction
