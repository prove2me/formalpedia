-- Prove2me | solution 1 for GlobalTheory.FlagZ.Univ.mem_sub_iff_cellCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:17.704083+00:00
-- url     : https://prove2.me/submissions/da5359ab-fe01-41e3-b065-acb30393f379

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStalkColumnSpanStatement
import Definitions.hex_c7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagPointStalkStatement
import Definitions.hex_67.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagStalkSpanStatement
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrameStatement
import Definitions.hex_19.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameMembershipStatement
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExistsStatement
import Definitions.hex_43.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExistsStatement
import Definitions.hex_fc.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRank
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_sub
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_0f.hex_00.Thm_GlobalTheory_T_cell_columns_frame
import Theorems.hex_76.hex_6f.Thm_GlobalTheory_T_cell_flag_point_stalk
import Theorems.hex_4b.hex_a7.Thm_GlobalTheory_T_cell_flag_stalk_span
import Theorems.hex_42.hex_43.Thm_GlobalTheory_T_flag_stalk_column_span
import Theorems.hex_ae.hex_81.Thm_GlobalTheory_T_subbundle_frame_membership
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
namespace GlobalTheory.FlagZ.Univ
theorem _root_.solution (ι : Type) [Fintype ι] (N : ℕ) (τ : ι) (l : ℕ) (w : ι → Equiv.Perm (Fin N))
    (V : (Fl ι N).Opens) (h : V ≤ cellOpen ι N w) (a : Fin N → Γ(Fl ι N, V)) :
    (∑ j, a j • resM _ h (cellCol ι N w τ j)) ∈ (sub ι N τ l).sec V ↔ ∀ j : Fin N, l ≤ (j : ℕ) → a j = 0 :=
  GlobalTheory.T.subbundle_frame_membership _ (GlobalTheory.T.cell_columns_frame ι N w τ) _ _
    (fun y hy => (GlobalTheory.T.flag_stalk_column_span ι N τ l y _ (GlobalTheory.T.cell_flag_point_stalk ι N w y hy)).trans (GlobalTheory.T.cell_flag_stalk_span ι N w τ l y hy)) h a
end GlobalTheory.FlagZ.Univ
