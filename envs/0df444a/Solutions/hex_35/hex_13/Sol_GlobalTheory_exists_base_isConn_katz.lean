-- Prove2me | solution 1 for GlobalTheory.exists_base_isConn_katz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:11:58.065842+00:00
-- url     : https://prove2.me/submissions/4568f22c-7e4b-441a-b702-5c4fb50546cc

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConnStatement
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinatesStatement
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawOfIsLawOfStatement
import Definitions.hex_b9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfAddFormalGroupLawEvalPointsStatement
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedExtensionOfSeriesPairStatement
import Definitions.hex_05.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationOfSeriesPairsStatement
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Definitions.hex_38.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinate
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogReducesStatement
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstZero
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapExists
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionMap
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleFreeFiniteOfReduction
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModNoPTorsion
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapStatement
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesSemilinearPDivGroupHomChaStatement
import Definitions.hex_fb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearPDivGroupHomChartConstantCoeffSubstStatement
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartSemilinearHomIsFormalGrouStatement
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationNaturalSemilinearStatement
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithmsStatement
import Definitions.hex_80.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedDieudonneFunctorQuasiLogarithms
import Theorems.hex_6d.hex_ac.Thm_GlobalTheory_chartPull_exists
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_chartPull_comp
import Theorems.hex_aa.hex_15.Thm_GlobalTheory_chartPull_id
import Theorems.hex_3b.hex_bb.Thm_GlobalTheory_chartPull_add
import Theorems.hex_50.hex_3b.Thm_GlobalTheory_chartPull_red
import Theorems.hex_7c.hex_e2.Thm_GlobalTheory_chartPull_frob
import Theorems.hex_3c.hex_3d.Thm_GlobalTheory_chartPull_isPull
import Theorems.hex_3a.hex_2d.Thm_GlobalTheory_isChartPull_comp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b3.hex_a6.Thm_GlobalTheory_AddGraph_red_surjective
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6a.hex_86.Thm_GlobalTheory_Katz_WittHaus_haus
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_Katz_mod_noPTorsion
import Theorems.hex_5f.hex_5e.Thm_GlobalTheory_Katz_reductionMap
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_02.hex_27.Thm_GlobalTheory_PDivGroup_finrank_rigExt_omega
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_70.hex_8e.Thm_GlobalTheory_SemilocalBasis_red_surjective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_d7.hex_2b.Thm_GlobalTheory_T_connectedPDivGroup_formalLaw_coordinates
import Theorems.hex_eb.hex_97.Thm_GlobalTheory_T_eq_zero_of_formalGroupLawCoboundaryOne_eq_zero
import Theorems.hex_2d.hex_0a.Thm_GlobalTheory_T_exists_connectedPDivGroupChart_of_isConn
import Theorems.hex_a5.hex_16.Thm_GlobalTheory_T_exists_rigidifiedExtension_of_series_pair
import Theorems.hex_65.hex_8d.Thm_GlobalTheory_T_isCommFormalGroupLaw_of_isLawOf
import Theorems.hex_a4.hex_1e.Thm_GlobalTheory_T_rigidifiedExtension_presentation_of_series_pairs
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_7a.hex_1c.Thm_GlobalTheory_wittModule_free_finite_of_reduction
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime],
    ∃ B : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsConn), B.Katz := by
  intro p _
  have hch : ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), G.IsConn →
      ∃ (d : ℕ) (c : Chart G d) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), c.IsLawOf μ := by
    intro k _ _ _ G hG
    obtain ⟨d, ⟨c⟩⟩ := GlobalTheory.T.exists_connectedPDivGroupChart_of_isConn p k (CharP.cast_eq_zero k p) G hG
    obtain ⟨μ, hμ⟩ := (GlobalTheory.T.connectedPDivGroup_formalLaw_coordinates p k d G c).1
    exact ⟨d, c, μ, hμ⟩
  choose d c μ hc using hch
  have hlaw : ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (hG : G.IsConn),
      IsLaw (μ k G hG) := fun k _ _ _ G hG => GlobalTheory.T.isCommFormalGroupLaw_of_isLawOf p k _ G _ _ (hc k G hG)
  choose ρ hρ using fun (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k)
    (hG : G.IsConn) => GlobalTheory.T.exists_rigidifiedExtension_of_series_pair p k (d k G hG) G (c k G hG)
  choose r hr hsurj hker using fun (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k)
    (hG : G.IsConn) => GlobalTheory.Katz.reductionMap p k (d k G hG) (μ k G hG) (hlaw k G hG) G.RigExt (ρ k G hG)
      (GlobalTheory.T.rigidifiedExtension_presentation_of_series_pairs p k _ G _ _ _ (hc k G hG) (hρ k G hG))
  choose P hP using fun (k k' : Type) [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p]
    [PerfectRing k' p] (σ : k →+* k') (G : PDivGroup p k) (G' : PDivGroup p k') (d e : ℕ) (cc : Chart G d)
    (cc' : Chart G' e) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k)
    (ν' : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k') (hμ' : IsLaw μ') (hν' : IsLaw ν')
    (hc1 : cc.IsLawOf μ') (hc2 : cc'.IsLawOf ν') (s : SemiHom σ G' G) =>
    chartPull_exists cc cc' hμ' hν' hc1 hc2 s
  have hff : ∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (hG : G.IsConn),
      Module.Free (WittVector p k) (Mod p (hlaw k G hG)) ∧ Module.Finite (WittVector p k) (Mod p (hlaw k G hG)) := by
    intro k _ _ _ G hG
    haveI : Module.Finite k G.RigExt :=
      (GlobalTheory.PDivGroup.finrank_rigExt_omega p k (CharP.cast_eq_zero k p) G).2.1
    exact GlobalTheory.wittModule_free_finite_of_reduction p k _ G.RigExt (r k G hG)
      (GlobalTheory.Katz.WittHaus.haus p k _ _ (hlaw k G hG))
      (GlobalTheory.Katz.mod_noPTorsion p k _ _ (hlaw k G hG)
        (GlobalTheory.T.eq_zero_of_formalGroupLawCoboundaryOne_eq_zero p k (CharP.cast_eq_zero k p) _ G _ _ (hc k G hG)))
      (hsurj k G hG) (fun x => (hker k G hG x).1)
  let B : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsConn) :=
    { M := @fun k _ _ _ G hG => ModuleCat.of (WittVector p k) (Mod p (hlaw k G hG))
      smap := @fun k k' _ _ _ _ _ _ σ G' G h' h s =>
        (P k k' σ G G' _ _ (c k G h) (c k' G' h') _ _ (hlaw k G h) (hlaw k' G' h') (hc k G h) (hc k' G' h')
          s).toAddMonoidHom
      red := @fun k _ _ _ G hG => r k G hG
      free := @fun k _ _ _ G hG => (hff k G hG).1
      finite := @fun k _ _ _ G hG => (hff k G hG).2
      red_surjective := @fun k _ _ _ G hG => hsurj k G hG
      red_eq_zero := @fun k _ _ _ G hG => hker k G hG
      smap_smul := @fun k k' _ _ _ _ _ _ σ G' G h' h s a m =>
        (P k k' σ G G' _ _ (c k G h) (c k' G' h') _ _ (hlaw k G h) (hlaw k' G' h') (hc k G h) (hc k' G' h')
          s).map_smulₛₗ a m
      smap_id := @fun k _ _ _ G h m =>
        chartPull_id (c k G h) (hlaw k G h) _ (hP k k (RingHom.id k) G G _ _ (c k G h) (c k G h) _ _ (hlaw k G h)
          (hlaw k G h) (hc k G h) (hc k G h) (SemiHom.ofHom (𝟙 G))) m
      smap_add := @fun k _ _ _ G H hG hH f g m =>
        chartPull_add (c k G hG) (c k H hH) (hlaw k G hG) (hlaw k H hH) (hc k H hH) f g _ _ _
          (hP k k (RingHom.id k) H G _ _ (c k H hH) (c k G hG) _ _ (hlaw k H hH) (hlaw k G hG) (hc k H hH)
            (hc k G hG) (SemiHom.ofHom f))
          (hP k k (RingHom.id k) H G _ _ (c k H hH) (c k G hG) _ _ (hlaw k H hH) (hlaw k G hG) (hc k H hH)
            (hc k G hG) (SemiHom.ofHom g))
          (hP k k (RingHom.id k) H G _ _ (c k H hH) (c k G hG) _ _ (hlaw k H hH) (hlaw k G hG) (hc k H hH)
            (hc k G hG) (SemiHom.ofHom (f + g))) m
      smap_comp := @fun k k' k'' _ _ _ _ _ _ _ _ _ σ τ υ G'' G' G h'' h' h s t u hu m =>
        chartPull_comp (c k G h) (c k' G' h') (c k'' G'' h'') (hlaw k G h) (hlaw k' G' h') (hlaw k'' G'' h'')
          s t u hu _ _ _
          (hP k k' σ G G' _ _ (c k G h) (c k' G' h') _ _ (hlaw k G h) (hlaw k' G' h') (hc k G h) (hc k' G' h') s)
          (hP k' k'' τ G' G'' _ _ (c k' G' h') (c k'' G'' h'') _ _ (hlaw k' G' h') (hlaw k'' G'' h'')
            (hc k' G' h') (hc k'' G'' h'') t)
          (hP k k'' υ G G'' _ _ (c k G h) (c k'' G'' h'') _ _ (hlaw k G h) (hlaw k'' G'' h'') (hc k G h)
            (hc k'' G'' h'') u) m
      red_smap := @fun k k' _ _ _ _ _ _ σ G' G h' h s m =>
        chartPull_red (c k G h) (c k' G' h') (hlaw k G h) (hlaw k' G' h') (hc k G h) (hc k' G' h') s _
          (hP k k' σ G G' _ _ (c k G h) (c k' G' h') _ _ (hlaw k G h) (hlaw k' G' h') (hc k G h) (hc k' G' h') s)
          (ρ k G h) (ρ k' G' h') (hρ k G h) (hρ k' G' h') (r k G h) (r k' G' h') (hr k G h) (hr k' G' h') m }
  have hid : ∀ {k : Type} [Field k] (G : PDivGroup p k) (n : ℕ) (a : G.A n),
      (SemiHom.ofHom (𝟙 G)).app n a = a := fun G n a => rfl
  refine ⟨B, @fun k _ _ _ G h d' cc μ' hμ' hcc =>
    { toFun := P k k (RingHom.id k) G G _ _ (c k G h) cc _ _ (hlaw k G h) hμ' (hc k G h) hcc
        (SemiHom.ofHom (𝟙 G))
      invFun := P k k (RingHom.id k) G G _ _ cc (c k G h) _ _ hμ' (hlaw k G h) hcc (hc k G h)
        (SemiHom.ofHom (𝟙 G))
      map_add' := map_add _
      map_smul' := fun a x => by
        refine (LinearMap.map_smulₛₗ _ a x).trans ?_
        congr 1
      left_inv := fun x =>
        (chartPull_comp (c k G h) cc (c k G h) (hlaw k G h) hμ' (hlaw k G h) (SemiHom.ofHom (𝟙 G))
          (SemiHom.ofHom (𝟙 G)) (SemiHom.ofHom (𝟙 G)) (fun n a => rfl) _ _ _
          (hP k k (RingHom.id k) G G _ _ (c k G h) cc _ _ (hlaw k G h) hμ' (hc k G h) hcc _)
          (hP k k (RingHom.id k) G G _ _ cc (c k G h) _ _ hμ' (hlaw k G h) hcc (hc k G h) _)
          (hP k k (RingHom.id k) G G _ _ (c k G h) (c k G h) _ _ (hlaw k G h) (hlaw k G h) (hc k G h)
            (hc k G h) _) x).symm.trans
          (chartPull_id (c k G h) (hlaw k G h) _
            (hP k k (RingHom.id k) G G _ _ (c k G h) (c k G h) _ _ (hlaw k G h) (hlaw k G h) (hc k G h)
              (hc k G h) _) x)
      right_inv := fun x =>
        (chartPull_comp cc (c k G h) cc hμ' (hlaw k G h) hμ' (SemiHom.ofHom (𝟙 G))
          (SemiHom.ofHom (𝟙 G)) (SemiHom.ofHom (𝟙 G)) (fun n a => rfl) _ _ _
          (hP k k (RingHom.id k) G G _ _ cc (c k G h) _ _ hμ' (hlaw k G h) hcc (hc k G h) _)
          (hP k k (RingHom.id k) G G _ _ (c k G h) cc _ _ (hlaw k G h) hμ' (hc k G h) hcc _)
          (hP k k (RingHom.id k) G G _ _ cc cc _ _ hμ' hμ' hcc hcc _) x).symm.trans
          (chartPull_id cc hμ' _ (hP k k (RingHom.id k) G G _ _ cc cc _ _ hμ' hμ' hcc hcc _) x) }, ?_⟩
  intro k _ _ _ G h d' cc μ' hμ' hcc
  refine ⟨chartPull_frob cc hμ' _ ?_, ?_⟩
  · have hin := isChartPull_comp cc (c k G h) (c k G h) hμ' (hlaw k G h) (hlaw k G h) hcc (hc k G h)
      (SemiHom.ofHom (𝟙 G)) (absFrob (Dieu.p_eq_zero p k) G) (absFrob (Dieu.p_eq_zero p k) G)
      (fun n a => rfl) _ _
      (hP k k (RingHom.id k) G G _ _ cc (c k G h) _ _ hμ' (hlaw k G h) hcc (hc k G h) _)
      (hP k k _ G G _ _ (c k G h) (c k G h) _ _ (hlaw k G h) (hlaw k G h) (hc k G h) (hc k G h) _)
    exact isChartPull_comp cc (c k G h) cc hμ' (hlaw k G h) hμ' hcc hcc
      (absFrob (Dieu.p_eq_zero p k) G) (SemiHom.ofHom (𝟙 G)) (absFrob (Dieu.p_eq_zero p k) G)
      (fun n a => rfl) _ _ hin
      (hP k k (RingHom.id k) G G _ _ (c k G h) cc _ _ (hlaw k G h) hμ' (hc k G h) hcc _)
  · intro H h' d'' c' ν hν hc' f φ _ hφ
    refine chartPull_isPull cc c' hμ' hν f φ hφ _ ?_
    have hin := isChartPull_comp c' (c k H h') (c k G h) hν (hlaw k H h') (hlaw k G h) hc' (hc k G h)
      (SemiHom.ofHom (𝟙 H)) (SemiHom.ofHom f) (SemiHom.ofHom f)
      (fun n a => rfl) _ _
      (hP k k (RingHom.id k) H H _ _ c' (c k H h') _ _ hν (hlaw k H h') hc' (hc k H h') _)
      (hP k k _ H G _ _ (c k H h') (c k G h) _ _ (hlaw k H h') (hlaw k G h) (hc k H h') (hc k G h) _)
    exact isChartPull_comp c' (c k G h) cc hν (hlaw k G h) hμ' hc' hcc
      (SemiHom.ofHom f) (SemiHom.ofHom (𝟙 G)) (SemiHom.ofHom f)
      (fun n a => rfl) _ _ hin
      (hP k k (RingHom.id k) G G _ _ (c k G h) cc _ _ (hlaw k G h) hμ' (hc k G h) hcc _)
end GlobalTheory
