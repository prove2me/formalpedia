-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LieAlgebraAction.hasFDerivAt_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:07:58.073735+00:00
-- url     : https://prove2.me/submissions/5f8ffd98-a054-4c3b-a301-e8532b71e45c

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
import Theorems.hex_f7.hex_e3.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_lm_mul_inv
import Theorems.hex_53.hex_72.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_inverse_lm
import Theorems.hex_07.hex_ed.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_orb_mul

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
theorem _root_.solution (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {v : X} {D : LieI ι a →L[ℝ] X}
    (hD : HasFDerivAt (orb ρ v) D (oneI ι a)) {M : LieI ι a} (hM : IsUnit (Matrix.of M)) :
    HasFDerivAt (orb ρ v) ((((ρ hM.unit).restrictScalars ℝ).comp D).comp (Ring.inverse (lm M))) M := by
  rw [inverse_lm hM]
  have h1 : lm (invL M) M = oneI ι a := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hM
    change Matrix.of.symm ((Matrix.of M)⁻¹ * Matrix.of M) = Matrix.of.symm 1
    rw [Matrix.nonsing_inv_mul _ hd]
  have hD' : HasFDerivAt (orb ρ v) D (lm (invL M) M) := by rw [h1]; exact hD
  have hc := (((ρ hM.unit).restrictScalars ℝ).hasFDerivAt).comp M (hD'.comp M (lm (invL M)).hasFDerivAt)
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z => ?_)
  change orb ρ v Z = ρ hM.unit (orb ρ v (lm (invL M) Z))
  rw [← orb_mul]
  congr 1
  exact (lm_mul_inv hM Z).symm
end PositivityTheory.jumpWindows.LieAlgebraAction
