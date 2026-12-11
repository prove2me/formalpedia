-- Prove2me | solution 1 for GlobalTheory.PDivGroup.exists_sub_mem_span_absFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:02:05.266127+00:00
-- url     : https://prove2.me/submissions/bf1b049d-7679-4974-8292-72f3a840859d

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
import Theorems.hex_21.hex_d5.Thm_GlobalTheory_PDivGroup_omegaMap_frobTwistMap_surjective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a9.hex_c9.Thm_GlobalTheory_PDivGroup_range_rigExtMap_verschiebung_le
import Theorems.hex_82.hex_51.Thm_GlobalTheory_PDivGroup_rigExtMap_comp
import Theorems.hex_02.hex_ae.Thm_GlobalTheory_PDivGroup_rigExtMap_rigOfOmega
import Theorems.hex_45.hex_9a.Thm_GlobalTheory_PDivGroup_verschiebung_naturality
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_19.hex_6b.Thm_GlobalTheory_T_dieudonne_ranks_field_char_p
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] (h : (p : K) = 0) {G H : PDivGroup p K}
  (f : G ⟶ H)
include h
namespace GlobalTheory.PDivGroup
theorem _root_.solution (hW : Published.BarsottiTateDieudonne.WittModule)
    (hf : Function.Surjective (omegaMap G H f)) (x : G.RigExt) :
    ∃ y, x - rigExtMap f y ∈ Submodule.span K (Set.range (absFrob h G).rig) := by
  obtain ⟨-, -, -, -, -, g₁, g₂⟩ := T.dieudonne_ranks_field_char_p hW p K h G
  obtain ⟨-, -, -, h₁, -⟩ := T.dieudonne_ranks_field_char_p hW p K h H
  obtain ⟨w, hw⟩ := range_rigExtMap_verschiebung_le h G ⟨x, rfl⟩
  obtain ⟨w, rfl⟩ := omegaMap_frobTwistMap_surjective h f hf w
  obtain ⟨y, hy⟩ := h₁.ge (LinearMap.mem_range_self _ w)
  refine ⟨y, (g₁.trans g₂).le (LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_)))⟩
  have e₁ := LinearMap.congr_fun (rigExtMap_comp (frobTwistMap h f) (verschiebung h H)) y
  have e₂ := LinearMap.congr_fun (rigExtMap_comp (verschiebung h G) f) y
  rw [verschiebung_naturality] at e₁
  exact hw.symm.trans ((rigExtMap_rigOfOmega _ w).symm.trans
    ((congrArg (rigExtMap (frobTwistMap h f)) hy.symm).trans (e₁.symm.trans e₂)))
end GlobalTheory.PDivGroup
