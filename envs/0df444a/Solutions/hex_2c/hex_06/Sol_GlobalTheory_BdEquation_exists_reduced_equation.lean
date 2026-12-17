-- Prove2me | solution 1 for GlobalTheory.BdEquation.exists_reduced_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:49:32.281631+00:00
-- url     : https://prove2.me/submissions/018fca15-a208-4520-b88f-1f2ad0e77625

import Mathlib
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierCompl
import Definitions.hex_eb.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedCartierDivisorOfSncClosed
import Definitions.hex_a2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalBoundaryLocalEquation
import Theorems.hex_f1.hex_c1.Thm_GlobalTheory_BdEquation_dvd_pow_of_vanishing
import Theorems.hex_a4.hex_4a.Thm_GlobalTheory_BdEquation_exists_section
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_69.hex_43.Thm_GlobalTheory_ArcCM_Letters_exists_section
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c8.hex_e9.Thm_GlobalTheory_BoundaryDivisor_stalkMap_bijective
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_ChartCmp_JEq_refl
import Theorems.hex_16.hex_52.Thm_GlobalTheory_CompProport_exists_iso
import Theorems.hex_59.hex_19.Thm_GlobalTheory_CompRat_FixedConst_exists_section
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_CoordToExt_exists_iso
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_93.hex_94.Thm_GlobalTheory_DetExtendZero_IsExtValue_change
import Theorems.hex_d5.hex_42.Thm_GlobalTheory_DetLine_FromGeneric_exists_section
import Theorems.hex_ef.hex_67.Thm_GlobalTheory_Ex_AbPartIso_exists_iso
import Theorems.hex_c9.hex_d5.Thm_GlobalTheory_Ex_AllLevels_exists_iso
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_d8.hex_2e.Thm_GlobalTheory_FamSpan_exists_iso
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_FieldPointGraph_exists_section
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_dd.hex_33.Thm_GlobalTheory_FlagBundle_exists_flagCpt
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_FormalExt_exists_iso
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_GenLimit_exists_section
import Theorems.hex_fc.hex_f2.Thm_GlobalTheory_GenericChart_exists_section
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_GenericIso_GenericRel_exists_iso
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_b0.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticBasisLevel_SamePoint_refl
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_bb.hex_d2.Thm_GlobalTheory_LN_PreUnique_exists_iso
import Theorems.hex_63.hex_86.Thm_GlobalTheory_LocM_Curve_exists_iso
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_ea.hex_5d.Thm_GlobalTheory_LocM_SameFlag_refl
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_MapToProj_exists_iso
import Theorems.hex_86.hex_f7.Thm_GlobalTheory_MorAlgIdeal_exists_section
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_MorAlg_exists_section
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_e7.hex_f8.Thm_GlobalTheory_ObjDescent_exists_congr
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_ProjVar_Var_exists_iso
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_exists_iso
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_eb.hex_40.Thm_GlobalTheory_SS_LawDef_exists_section
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SS_LiftTorus_exists_section
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_SS_StalkGlue_exists_section
import Theorems.hex_b1.hex_9f.Thm_GlobalTheory_SS_StrictGrp_exists_section
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ee.hex_97.Thm_GlobalTheory_SectionAut_exists_iso
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SemiAbelianDescent_exists_section
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_SpecialAmple_exists_iso
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_be.hex_56.Thm_GlobalTheory_T_exists_varieties_components_smooth_genericFibre
import Theorems.hex_cf.hex_f2.Thm_GlobalTheory_T_snc_toroidalGenericBoundary_of_snc_boundary
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_73.hex_55.Thm_GlobalTheory_ThickIso_exists_iso
import Theorems.hex_e0.hex_0f.Thm_GlobalTheory_TopOfFamily_exists_iso
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_TopOfFamily_exists_section
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_TorsionSections_exists_section
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_22.hex_32.Thm_GlobalTheory_UU_TowerEx_exists_congr
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_6b.hex_b1.Thm_GlobalTheory_UnitTheta_exists_section
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_VarFlag_smooth_gen
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_WeightPoint_exists_section
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_ZH_IsoCone_exists_iso
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_ZH_ThetaData_exists_iso
import Theorems.hex_7d.hex_7f.Thm_GlobalTheory_ZH_TorsionSection_exists_section
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_ZM_FamOf_exists_section
import Theorems.hex_fd.hex_45.Thm_GlobalTheory_ZM_FamilyScheme_exists_section
import Theorems.hex_98.hex_3e.Thm_GlobalTheory_ZM_SFam_exists_iso
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BdEquation
open GlobalTheory.Cartier GlobalTheory.ZH GlobalTheory.FlagBundle
namespace GlobalTheory.BdEquation
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses₂ → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (TF : TorFlag Xo c) (Z : Comp Xo c), FnAlgClosed Xo c → IsVariety₀ TF.X Z → ∀ y : Y₀ TF.X Z, y ∉ U₀ TF.X Z → ∃ (V : (Y₀ TF.X Z).Opens) (_ : y ∈ V) (t : Γ(Y₀ TF.X Z, V)), (∀ z (hz : z ∈ V), IsUnit (ger z hz t) ↔ z ∈ U₀ TF.X Z) ∧ (∀ (W : (Y₀ TF.X Z).Opens) (hW : W ≤ V) (f : Γ(Y₀ TF.X Z, W)), (∀ z (hz : z ∈ W), z ∉ U₀ TF.X Z → ger z hz f ∈ IsLocalRing.maximalIdeal ((Y₀ TF.X Z).presheaf.stalk z)) → ∀ z (hz : z ∈ W), ger z (hW hz) t ∣ ger z hz f) := by
  intro _ E _ _ _ H Dw l Xo c T Z hF _ y _
  have hsm := GlobalTheory.VarFlag.smooth_gen T.smooth
  obtain ⟨B, j, hB, hcov⟩ := GlobalTheory.T.exists_varieties_components_smooth_genericFibre E H Dw l Xo c c.F (RingHom.id c.F) T.Y c.F (RingEquiv.refl _) hF hsm
  have := (hB Z).1
  obtain ⟨C, f, hπ, -, hl⟩ :=
    GlobalTheory.FlagBundle.exists_flagCpt T.Y (RingEquiv.refl _) (GlobalTheory.T.snc_toroidalGenericBoundary_of_snc_boundary T.snc) (B Z) (j Z) (hB Z).2.2.1
  obtain ⟨h, hiso, hh, -, -⟩ := GlobalTheory.CompProport.exists_iso T Z B j hB hcov C f hπ hl
  have hmem : ∀ z : Y₀ T.X Z, h z ∉ CartierDiv.supp C.bd ↔ z ∈ U₀ T.X Z := fun z => by
    have e : GlobalTheory.Toroidal.genι T.Y (C.π (h z)) = T.X.π (inc₀ T.X Z z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hh]
    refine (not_congr (C.bd_supp (h z))).trans (not_not.trans ?_)
    change C.π (h z) ∈ Set.range T.Y.jQ ↔ T.X.π (inc₀ T.X Z z) ∈ Set.range T.Y.j
    refine exists_congr fun x => ?_
    rw [← e, Model.j, Scheme.Hom.comp_apply]
    exact (GlobalTheory.Toroidal.genι T.Y).isOpenEmbedding.injective.eq_iff.symm
  obtain ⟨V, hyV, t, ht, hrad⟩ := exists_section C.bd C.bd_eff C.bd_red (h y)
  have hg : ∀ z (hz : z ∈ h ⁻¹ᵁ V), ger z hz (h.app V t) = (h.stalkMap z).hom (ger (h z) hz t) :=
    fun z hz => (Scheme.Hom.germ_stalkMap_apply h V z hz t).symm
  have hu : ∀ z (hz : z ∈ h ⁻¹ᵁ V), IsUnit (ger z hz (h.app V t)) ↔ z ∈ U₀ T.X Z := fun z hz => by
    rw [hg, isUnit_map_iff]
    exact (ht (h z) hz).trans (hmem z)
  refine ⟨h ⁻¹ᵁ V, hyV, h.app V t, hu, fun W hW s hs z hz => ?_⟩
  obtain ⟨n, c', hc⟩ := dvd_pow_of_vanishing _ _ _ hu W hW s hs z hz
  have hb := GlobalTheory.BoundaryDivisor.stalkMap_bijective h z
  obtain ⟨b, hb'⟩ := hb.2 (ger z hz s)
  obtain ⟨c'', rfl⟩ := hb.2 c'
  rw [hg, ← hb', ← map_pow, ← map_mul] at hc
  rw [hg, ← hb']
  exact map_dvd _ (hrad _ _ b n ⟨c'', hb.1 hc⟩)
end GlobalTheory.BdEquation
