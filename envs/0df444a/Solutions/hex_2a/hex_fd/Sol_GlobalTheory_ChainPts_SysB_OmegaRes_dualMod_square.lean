-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.OmegaRes.dualMod_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:21:57.175339+00:00
-- url     : https://prove2.me/submissions/18219d23-8244-48eb-b7ea-2fdc641120a7

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFamily
import Theorems.hex_6a.hex_a3.Thm_GlobalTheory_ChainPts_SysB_OmegaRes_fst_dualMod
import Theorems.hex_43.hex_fe.Thm_GlobalTheory_ChainPts_SysB_OmegaRes_snd_dualMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_ConjPermutes_spMap_comp
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KS_KerZero_spMap_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_66.hex_13.Thm_GlobalTheory_ModelRelProbe_spMap_comp
import Theorems.hex_43.hex_80.Thm_GlobalTheory_PelTangent_spMap_comp
import Theorems.hex_58.hex_40.Thm_GlobalTheory_PolSpread_spMap_comp
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_RedPts_spMap_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_93.Thm_GlobalTheory_ShFam_OpenReg_spMap_comp
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_15.hex_8d.Thm_GlobalTheory_SplitReduction_spMap_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaCrit_spMap_comp
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_d6.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_spMap_comp
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver)
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.OmegaRes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {A A' : Type} [CommRing A] [CommRing A']
variable (p n : ℕ) [Algebra A A']
variable (A A')
namespace GlobalTheory.ChainPts.SysB.OmegaRes
theorem _root_.solution : (spOver (dualMod A A' p n)).left ≫ (spOver (epsTo A (ModPow p A n))).left =
    (spOver (epsTo A' (ModPow p A' n))).left ≫ spMap (dualMap (algebraMap A A')) := by
  refine (Cris.spMap_comp _ _).symm.trans (.trans (congrArg spMap ?_) (Cris.spMap_comp _ _))
  refine RingHom.ext fun y => TrivSqZeroExt.ext ?_ ?_
  · exact (fst_dualMod ..).trans ((congrArg _ (fst_epsTo _ y)).trans
      ((fst_epsTo _ (dualMap (algebraMap A A') y)).trans (congrArg (algebraMap A' _) (add_zero _))).symm)
  · exact (snd_dualMod ..).trans ((congrArg _ (snd_epsTo _ y)).trans
      ((snd_epsTo _ (dualMap (algebraMap A A') y)).trans (congrArg (algebraMap A' _) (zero_add _))).symm)
end GlobalTheory.ChainPts.SysB.OmegaRes
