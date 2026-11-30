-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_9edef7b9195d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:07.723942+00:00
-- url     : https://prove2.me/submissions/1a2d0d9a-9c4c-40fb-aa15-98f3e464d90a

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_85.hex_04.Thm_P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686
import Theorems.hex_3f.hex_75.Thm_P2M_GroundTheory_Heights__Heights_dualNorm_std_fc27163b1099
import Theorems.hex_72.hex_49.Thm_P2M_GroundTheory_Heights__Heights_contDiff_euclPot_53e03a97724f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (e : ℕ) :
    SmoothNear (zeroSet (affChartIdeal e)) fun x => Real.log ((HermNorm.std (e + 1)).dualNorm x) := by
  refine ⟨{x | x 0 ≠ 0}, isOpen_ne_fun (continuous_apply 0) continuous_const, fun x hx => ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, (mem_zeroSet_affChartIdeal x).1 hx]
    exact one_ne_zero
  · intro x hx
    have h0 : 0 < ‖x 0‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    have hpos : 0 < euclPot x :=
      lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ 0))
    have hf : (fun x => Real.log ((HermNorm.std (e + 1)).dualNorm x)) =
        fun x => Real.log (√(euclPot x)) := funext fun x => by rw [dualNorm_std]; rfl
    rw [hf]
    refine ContDiffAt.contDiffWithinAt ?_
    exact (Real.contDiffAt_log.2 (Real.sqrt_pos.2 hpos).ne').comp x
      ((Real.contDiffAt_sqrt hpos.ne').comp x (contDiff_euclPot _).contDiffAt)
end GroundTheory.Heights₂.Heights
