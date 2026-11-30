-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_proof_662daa2b2333
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:47:34.803039+00:00
-- url     : https://prove2.me/submissions/f29ce6dd-64b6-44f5-8daf-e48d120207ad

import Mathlib
import Definitions.hex_87.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
import Definitions.hex_71.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCoordArithOfFnField
import Definitions.hex_6a.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
import Definitions.hex_53.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricTransportSmooth
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
import Theorems.hex_68.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_isPullHerm_blockLine_ecef419a5068
import Theorems.hex_d9.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_pair_comp_blkV_zero_504ce15106be
import Theorems.hex_4f.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_pair_comp_blkV_one_5247dbeb9601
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
import Theorems.hex_6f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_blkV
import Theorems.hex_11.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_X_mem_coordIdeal_iff
import Theorems.hex_af.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbamix_smoothHerm_ofCone
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul
import Theorems.hex_8e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_eq_zero_iff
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open TwoBlockTop
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace TwoBlockTop
theorem _root_.solution (hPF : PFCoordStatement) (hIm : ImageCoordStatement) (hA : CoordArithOfFnField.Statement)
    (hF : TwoBlockFnField.Statement) (hS : MetricTransportSmooth.Statement) : TwoBlockTop.Statement := by
  classical
  intro D Ω _ _ κ _ I x B m m' hI hx _ hB hm hm'
  obtain ⟨hFp, hFB⟩ := hF Ω κ x B hB
  have hxA : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) x) (D + 1) := by
    rw [← coordIdeal_eq_mCoordIdeal]
    exact hx

  obtain ⟨i, hi⟩ := hx.2.1.2.2 ()
  have hx0 : x ≠ 0 := fun h => hi ((X_mem_coordIdeal_iff x _).mpr (by rw [h]; rfl))
  obtain ⟨B', -, hB'⟩ := isInvMat_mul hB
  have hBx0 : matAct B x ≠ 0 := fun h => hx0 ((matAct_eq_zero_iff hB' x).mp h)
  obtain ⟨⟨⟨⟩, i₀⟩, hi₀⟩ := Function.ne_iff.mp hx0
  obtain ⟨⟨⟨⟩, i₁⟩, hi₁⟩ := Function.ne_iff.mp hBx0

  have hpA : IsArithVar (mCoordIdeal (ι := FinTwoTypeFamily κ) (pair x (matAct B x))) (D + 1) :=
    hA Unit (GlobalTheory κ) (Fin 2) (FinTwoTypeFamily κ) Ω x (pair x (matAct B x)) (D + 1) ⟨0⟩
      (fun k => by
        fin_cases k
        · exact ⟨i₀, by simpa [pair] using hi₀⟩
        · exact ⟨i₁, by simpa [pair] using hi₁⟩) hFp.symm hxA
  have hBA : IsArithVar (mCoordIdeal (ι := GlobalTheory κ) (matAct B x)) (D + 1) :=
    hA Unit (GlobalTheory κ) Unit (GlobalTheory κ) Ω x (matAct B x) (D + 1) ⟨()⟩ (fun _ => ⟨i₁, hi₁⟩) hFB.symm hxA

  have key : ∀ (b : Fin 2) (z : Ix κ → Ω) (μ : ConeMetric ℂ (Ix κ)), pair x (matAct B x) ∘ blkV κ b = z →
      IsArithVar (mCoordIdeal (ι := GlobalTheory κ) z) (D + 1) →
      blockFnField (ι := GlobalTheory κ) z = blockFnField (ι := GlobalTheory κ) x → IsSmoothMetric μ →
      I (Fin 2) (FinTwoTypeFamily κ) (twoBlockIdeal x (matAct B x)) (D + 1) (fun _ => blockLine μ b) = top I z μ D := by
    intro b z μ hz hzA hzF hμ
    have himg : imageZ (blkV κ b) (mCoordIdeal (ι := FinTwoTypeFamily κ) (pair x (matAct B x))) = coordIdeal ℤ z := by
      rw [hIm Unit (GlobalTheory κ) (Fin 2) (FinTwoTypeFamily κ) (blkOf b) (blkV κ b) Ω _ (isBlockMap_blkV κ b), hz,
        coordIdeal_eq_mCoordIdeal]
    have h := hPF I hI Unit (GlobalTheory κ) (Fin 2) (FinTwoTypeFamily κ) (blkOf b) (blkV κ b) Ω (pair x (matAct B x)) (D + 1)
      (fun _ => HermLine.ofCone μ) (fun _ => blockLine μ b) (isBlockMap_blkV κ b) hpA
      (by rw [himg, coordIdeal_eq_mCoordIdeal]; exact hzA)
      (fun _ => gbamix_smoothHerm_ofCone hμ) (fun _ => isPullHerm_blockLine μ b)
    rw [IntermediateField.relfinrank_eq_one_iff.mpr (by rw [hz, hzF, hFp]), Nat.cast_one, one_mul] at h
    rw [top, ← himg]
    exact h
  exact ⟨key 0 x m (pair_comp_blkV_zero _ _) hxA rfl hm,
    key 1 (matAct B x) m' (pair_comp_blkV_one _ _) hBA hFB (hS κ B m m' hB hm hm')⟩
end TwoBlockTop
end GroundTheory.Heights₂.Heights.HilbertSamuel
