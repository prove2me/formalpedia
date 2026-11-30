-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:05.596481+00:00
-- url     : https://prove2.me/submissions/96cf5bd0-7688-4e57-bd65-4e799551fe40

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_f6.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_blkSq_pos_d9d62fdd0810
import Theorems.hex_96.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiff_blkSq_7fe3eb04c633
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution : ContDiffOn ℝ 𝕟 (proj (ι := ι)) (blocksNe ι) := by
  refine contDiffOn_pi.2 fun q => ?_
  unfold proj
  have hc : ContDiff ℝ 𝕟 (fun z : (Σ k, ι k) → ℂ => starRingEnd ℂ (z ⟨q.1, q.2.2⟩)) := by
    have := Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ (⟨q.1, q.2.2⟩ : Σ k, ι k)) (n := 𝕟)
    simpa [Function.comp_def, Complex.conjCLE_apply] using this
  refine ((contDiff_apply ℝ ℂ (⟨q.1, q.2.1⟩ : Σ k, ι k)).mul hc).contDiffOn.mul ?_
  refine ContDiffOn.inv ?_ fun z hz => ?_
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_blkSq q.1)).contDiffOn
  · exact_mod_cast (blkSq_pos hz q.1).ne'
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
