-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Fin3.moreD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T09:03:31.435248+00:00
-- url     : https://prove2.me/submissions/5e80976a-f11b-4002-8bcd-86253043f6ff

import Mathlib
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NchTOfTrue
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_62.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalHeckeDataStatement
import Definitions.hex_d3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NAllCWithLoc
import Definitions.hex_86.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReadingOfRowLiftFamilyMovedDataStatement
import Definitions.hex_81.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsT
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinksAnalyticHypothesesOfWeilRepHarishChandra
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwDatPsiValuesInLL
import Definitions.hex_f1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovedDataStateLocalisationsStatement
import Definitions.hex_ab.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedReadingsRelatedLocalizedAdelicDataStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesAtOfExpRelation
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricCharacterGridListKeptLocalizedStageStatement
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GroupTieOfLocalCoefficientStatement
import Definitions.hex_ce.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRowOfLocalAllStatement
import Definitions.hex_5d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMotiveAdjointWithLevelsStatement
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenAdjointOfReadRelationStatement
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MotiveThetaOfReadRelationStatement
import Definitions.hex_6d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitenessOfHyp
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_1d.hex_72.Thm_Formalism_L2_Host_IsChiPsi_rat
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_e9.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Herm_had
import Theorems.hex_36.hex_49.Thm_Formalism_MainNotions_Pk_Closed_large
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_9c.hex_3a.Thm_GlobalTheory_GeoGraft_Keeps_refl
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6a.hex_6e.Thm_GlobalTheory_HeightCounting_Fin3_geoL
import Theorems.hex_79.hex_ba.Thm_GlobalTheory_HeightCounting_Fin3_okL
import Theorems.hex_ff.hex_bf.Thm_GlobalTheory_HeightCounting_Fin3_xdD_all
import Theorems.hex_3f.hex_f7.Thm_GlobalTheory_HeightCounting_Fin3_ysL_fi
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_e5.hex_27.Thm_GlobalTheory_Mem_SRe_SameCar_refl
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_NRows_Inputs_ser
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_Pst_NoLog_IsLogP_gal
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ad.hex_8d.Thm_GlobalTheory_RowPar_Spec_Sub_refl
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_48.hex_9c.Thm_GlobalTheory_T_eigen_adjoint_of_read_relation
import Theorems.hex_90.hex_d4.Thm_GlobalTheory_T_exists_motive_adjoint_with_levels
import Theorems.hex_81.hex_0b.Thm_GlobalTheory_T_hecke_row_of_local_all
import Theorems.hex_87.hex_9e.Thm_GlobalTheory_T_motive_theta_of_read_relation
import Theorems.hex_47.hex_9a.Thm_GlobalTheory_T_series_at_of_exp_relation
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Fin3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
  {x : St P} (l : LC hL x)
variable {big : (Dof x).what₂.places.Pl → Finset ℂ} {L : LocAll (lay0 (Dof x))} (Sp : NdSpec l.a.A.pl l.mt.M l.c.ch big L.X L.T)
  (Au : AutSpec l.a.A l.mt.M l.c.tp.tup Sp.iq L.Y L.C) (ss : ∀ σ lam, IsSSRep (L.Z.rbar σ lam))
variable (al : AllL l L) (hLg : GlobalTheory.CoefDuty.Large (withLoc L))
variable {p0 : BaseLevelRowSide (w.D (oL x L).Z)} (Y : YT x L p0) (hY : YRel L Y)
namespace GlobalTheory.HeightCounting.Fin3
theorem _root_.solution {xd : ThData (Dof x)} (hxd : XdAll xd) : Nonempty (NMore (rowD l Sp Au ss al hLg Y hY) (datL x L).geo (xdD L xd)) := by
  obtain ⟨ad, had⟩ := GlobalTheory.T.exists_motive_adjoint_with_levels L l Y hY
  obtain ⟨ser⟩ := GlobalTheory.T.series_at_of_exp_relation L l al.a.exp al.exp
  have e : (natD l Sp Au ss al hLg).all.gal.mt = mtD L l := (by with_unfolding_all exact (al.mt :))
  have H : ∃ ad' : MtAd Y (natD l Sp Au ss al hLg).all.gal.mt, ad'.PV = pvL L l := by
    rw [e]; exact ⟨ad, had⟩
  obtain ⟨ad', had'⟩ := H
  have ser' : SerAt (ysL L l) (datL x L).geo.v₀ (expD L al.a.exp) ad'.PV (cfD x L) (pqD L l) := had'.symm ▸ ser
  exact ⟨{ ad := ad'
           fi := ysL_fi L l
           hecke := GlobalTheory.T.hecke_row_of_local_all L l
           cHk := (by with_unfolding_all exact ((fun i b Q => (⟨l.b.Bs.cHk i b Q, pow_one _⟩ : ∃ u : ((Dof x).ntw.O i)ˣ, (hkH l).cHk i b 1 Q =
             algebraMap ((Dof x).ntw.O i) (FractionRing ((Dof x).ntw.O i)) u)) :))
           eig := ⟨sbD L l, eigD L l, (by with_unfolding_all exact (l.b.Sb_le :)), (by with_unfolding_all exact ((HEq.refl l.rat.In.eig) :)), GlobalTheory.T.eigen_adjoint_of_read_relation L l Y hY⟩
           ser := (by with_unfolding_all exact (ser' :))
           tau := (by with_unfolding_all exact ((al.exp.tau l.b.tau) :))
           geo := geoL L l
           ok := okL L l
           th := GlobalTheory.T.motive_theta_of_read_relation L l Y hY
           xd := xdD_all L hxd
           large := (by with_unfolding_all exact (hLg :))
           labc := (by with_unfolding_all exact (l.a.labc :))
           zeta := (by with_unfolding_all exact (l.a.zeta :))
           pht := (by with_unfolding_all exact ((⟨l.a.fr, l.a.fr_jE, l.a.pht⟩ : ∃ fr : Formalism.L2.OmFrame (Dof x), fr.jE = l.a.jE ∧ PhtOn l.a.A.wd fr fun _ _ _ _ => True) :)) }⟩
end GlobalTheory.HeightCounting.Fin3
