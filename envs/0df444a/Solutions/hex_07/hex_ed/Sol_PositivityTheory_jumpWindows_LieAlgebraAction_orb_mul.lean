-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LieAlgebraAction.orb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:45.560421+00:00
-- url     : https://prove2.me/submissions/e50355b8-d24a-445e-a5ec-d1b757460405

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
import Theorems.hex_7a.hex_b1.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_orb_unit
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul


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
omit [Fintype ι]
namespace PositivityTheory.jumpWindows.LieAlgebraAction
theorem _root_.solution (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) (v : X) (g : GL (Fin a) (ι → ℂ)) (M : LieI ι a) :
    orb ρ v (Matrix.of.symm (g.val * Matrix.of M)) = ρ g (orb ρ v M) := by
  by_cases hM : IsUnit (Matrix.of M)
  · have h' : IsUnit (Matrix.of (Matrix.of.symm (g.val * Matrix.of M))) := by
      change IsUnit (g.val * Matrix.of M); exact g.isUnit.mul hM
    rw [orb_unit ρ v h', orb_unit ρ v hM]
    have : h'.unit = g * hM.unit := Units.ext rfl
    rw [this, map_mul]; rfl
  · have h' : ¬ IsUnit (Matrix.of (Matrix.of.symm (g.val * Matrix.of M))) := by
      intro h
      apply hM
      have e : Matrix.of M = (g⁻¹).val * (g.val * Matrix.of M) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [e]; exact (g⁻¹).isUnit.mul h
    unfold orb; rw [dif_neg hM, dif_neg h', map_zero]
end PositivityTheory.jumpWindows.LieAlgebraAction
