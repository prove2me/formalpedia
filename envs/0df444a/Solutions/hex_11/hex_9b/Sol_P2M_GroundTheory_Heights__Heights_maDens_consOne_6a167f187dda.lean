-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_maDens_consOne_6a167f187dda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:33:42.12035+00:00
-- url     : https://prove2.me/submissions/092e052c-71ed-45f6-aabd-c807b7ced072

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_7c.hex_74.Thm_P2M_GroundTheory_Heights__Heights_maDens_congr_7fc725ece6f1
import Theorems.hex_35.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_log_dualNorm_consOne_b5cecd8fac01
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {e : ℕ} (y : Fin e → ℂ) (s : (Fin e → ℂ) → Fin (e + 1) → ℂ)
    (hs : s =ᶠ[𝓝 y] fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ)) :
    ReciprocityTheory.AnForm.maDens
        (fun k => (fun (_ : Fin e) x => Real.log ((HermNorm.std (e + 1)).dualNorm x)) k ∘ s) y =
      fsChartDens e y := by
  rw [maDens_congr (G := fun _ y' => (1 / 2) * Real.log (1 + ∑ i, ‖y' i‖ ^ 2)) fun k => ?_]
  · exact (FourB.FubiniStudyChartDensity.proof e y y).2
  · filter_upwards [hs] with y' hy'
    simp only [Function.comp_apply, hy', log_dualNorm_consOne]
end GroundTheory.Heights₂.Heights
