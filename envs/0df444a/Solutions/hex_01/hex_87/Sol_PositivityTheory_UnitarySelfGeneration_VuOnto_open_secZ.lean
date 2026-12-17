-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.VuOnto.open_secZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:19.331916+00:00
-- url     : https://prove2.me/submissions/5128c304-08a2-4c6c-86e4-7833455f3719

import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_56.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEvenSecEvRNeZero
import Definitions.hex_e1.hex_0a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
import Theorems.hex_ad.hex_bf.Thm_PositivityTheory_UnitarySelfGeneration_VuOnto_sec_frBorZ
import Theorems.hex_f9.hex_e8.Thm_DifferentiableLines_chr_add
import Theorems.hex_a9.hex_6a.Thm_DifferentiableLines_chr_mul
import Theorems.hex_6c.hex_e5.Thm_DifferentiableLines_chr_ne_zero
import Theorems.hex_32.hex_9b.Thm_DifferentiableLines_chr_zero
import Theorems.hex_98.hex_df.Thm_DifferentiableLines_exists_chart_frBor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_ad.hex_92.Thm_GlobalTheory_ArcLie_Cv_unique
import Theorems.hex_3f.hex_e5.Thm_GlobalTheory_ArcQ_FrUniq_unique
import Theorems.hex_3f.hex_af.Thm_GlobalTheory_ArcQ_TanPart_IsMul_push
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_ee.hex_63.Thm_GlobalTheory_AutFin_Acts_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_d8.hex_03.Thm_GlobalTheory_CompHt_IsImageDeg_unique
import Theorems.hex_41.hex_f5.Thm_GlobalTheory_CompHt_IsLimSlope_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_98.hex_88.Thm_GlobalTheory_EtaVal_Fib_SecTie_unique
import Theorems.hex_1c.hex_02.Thm_GlobalTheory_Ex_Arch_fibSec
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_d0.hex_02.Thm_GlobalTheory_ExpTan_IsJet_unique
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_73.hex_db.Thm_GlobalTheory_FlagMod_Frames_ev_LL_g
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_e7.hex_9a.Thm_GlobalTheory_FlagTan_IsShift_unique
import Theorems.hex_1f.hex_36.Thm_GlobalTheory_FlagTan_IsVert_unique
import Theorems.hex_46.hex_ef.Thm_GlobalTheory_FormalCocycle_ev_eq
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_06.hex_8e.Thm_GlobalTheory_GeomConn_ReadOn_unique
import Theorems.hex_c0.hex_fa.Thm_GlobalTheory_GtDict_IsFamFn_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_3e.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DegreeAdditiveFrobenius_IsFiniteOfDegree_unique
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EqualVolumeMeanCorrection_IsSlope_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_9f.hex_f2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PositiveSignKForm_IsPosSign_unique
import Theorems.hex_20.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RamifiedCoverPairIsomorphism_IsShortRule_unique
import Theorems.hex_4a.hex_31.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ReadingWithSpecialisation_IsModulus_unique
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_c9.hex_62.Thm_GlobalTheory_KS_Exist_ev_eq
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_KeyFam_SameLam_IsProd_unique
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_1b.hex_10.Thm_GlobalTheory_KeyRoot_IsVal_unique
import Theorems.hex_56.hex_1f.Thm_GlobalTheory_KeySmoothBase_ValueAt_unique
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_58.hex_21.Thm_GlobalTheory_ProjVar_Var_HasVal_unique
import Theorems.hex_54.hex_b7.Thm_GlobalTheory_PsiScalUnit_ev_eq
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3e.hex_41.Thm_GlobalTheory_SS_WtRat_chr_add
import Theorems.hex_56.hex_73.Thm_GlobalTheory_SS_WtRat_chr_mul
import Theorems.hex_f5.hex_fa.Thm_GlobalTheory_SS_WtRat_chr_zero
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_ShFam_Descent_BM_unique
import Theorems.hex_29.hex_15.Thm_GlobalTheory_ShFam_Descent_Rep_unique
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_ShFam_Descent_Val_unique
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_88.hex_62.Thm_GlobalTheory_ThetaOfArc_Same_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3b.hex_8b.Thm_GlobalTheory_TorusConst_ev_eq
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_4d.hex_35.Thm_GlobalTheory_TrueCx_IsFlatSec_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt DifferentiableLines
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.VuOnto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology
namespace PositivityTheory.UnitarySelfGeneration.VuOnto
theorem _root_.solution {V : Unf Xo c σ r} (hU : IsUnf V) (T : TorFlag Xo c) {e : Ix D → ℤ} {k : V.Comp}
    {la : ReciprocityTheory.ChartRestriction.G.FD.Wt (V.X k).Ψ r} (hT : Tw V e k la) {P : Frame (V.X k).Ψ r → ℂ} (hP : (V.X k).IsSec la P) :
    ∃ h ∈ GlobalTheory.CxPts.fibSec (flagStr T.X) σ (T.X.LL e), Reads V T e k P h ∧ OffZero V T k h := by
  classical
  obtain ⟨-, g1, g2, g3⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H D l Xo c (CAt σ)
  have hex : ∀ (i : T.X.F.J) (z : Sp (CAt σ) ⟶ T.X.YY), ∃ v : ℂ,
      (∀ (x : (V.X k).dom) (hz : ⊤ ≤ z ⁻¹ᵁ T.X.F.U i) (Q : FrPt Xo c (CAt σ)) (t : Ix D → (CAt σ)ˣ),
        T.X.F.ChartFr i z hz Q → FrBor t Q (V.un k x) → P x.1 = chr e t * v) ∧
      ((¬ ⊤ ≤ z ⁻¹ᵁ T.X.F.U i ∨ ∀ x : (V.X k).dom, T.X.ptY (V.un k x) ≠ z) → v = 0) := by
    intro i z
    by_cases h : ∃ (x : (V.X k).dom) (hz : ⊤ ≤ z ⁻¹ᵁ T.X.F.U i) (Q : FrPt Xo c (CAt σ)) (t : Ix D → (CAt σ)ˣ),
        T.X.F.ChartFr i z hz Q ∧ FrBor t Q (V.un k x)
    · obtain ⟨x₀, hz₀, Q₀, t₀, hQ₀, ht₀⟩ := h
      refine ⟨(chr e t₀)⁻¹ * P x₀.1, fun x hz Q t hQ ht => ?_, fun h => ?_⟩
      · obtain rfl : Q₀ = Q := hQ₀.unique hQ
        have h1 := sec_frBorZ hU hT hP (g1 _ _ _ _ _ (g2 _ _ _ ht₀) ht)
        have h2 : chr e t = chr e t₀ * chr e (t₀⁻¹ * t) := by rw [← chr_mul, mul_inv_cancel_left]
        rw [h1, h2]
        have := chr_ne_zero e t₀
        field_simp
        try exact mul_comm _ _
      · exact (h.elim (fun h => h hz₀) fun h =>
          h x₀ (GlobalTheory.FlagMod.FlagCover.eq_ptY (hQ₀.lies.frBor ht₀)).symm).elim
    · exact ⟨0, fun x hz Q t hQ ht => (h ⟨x, hz, Q, t, hQ, ht⟩).elim, fun _ => rfl⟩
  choose v hv hv0 using hex
  refine ⟨fun i y => v i y.1, ⟨fun i j y hi hj => ?_, fun i y hi => hv0 i y.1 (Or.inl hi)⟩,
    fun x hx i y hz Q t _ hQ ht => hv i y.1 ⟨x, hx⟩ hz Q t hQ ht,
    fun i y h => hv0 i y.1 (Or.inr fun x => h x.1 x.2)⟩
  by_cases h : ∃ x : (V.X k).dom, T.X.ptY (V.un k x) = y.1
  · obtain ⟨x, hx⟩ := h
    obtain ⟨Q, t, hQ, ht⟩ := exists_chart_frBor T (V.un k x) i hx hi
    obtain ⟨Q', t', hQ', ht'⟩ := exists_chart_frBor T (V.un k x) j hx hj
    have hh : ⊤ ≤ (y.1 : Sp (CAt σ) ⟶ T.X.YY) ⁻¹ᵁ (T.X.F.U i ⊓ T.X.F.U j) := GlobalTheory.FlagMod.le_preimage_inf hi hj
    have h1 := g3 _ _ _ _ ht (g1 _ _ _ _ _ (hQ.frBor hQ' hh) ht')
    have h2 := (hv i y.1 x hi Q t hQ ht).symm.trans (hv j y.1 x hj Q' t' hQ' ht')
    have h3 : GlobalTheory.CxPts.gv (flagStr T.X) σ (T.X.LL e) i j y = chr (-e) (T.X.F.TAt (S := CAt σ) i j y.1 hh) :=
      (GlobalTheory.CxPts.ev_eq (p := flagStr T.X) (σ := σ) (y := y) (U := T.X.F.U i ⊓ T.X.F.U j) hh _).trans
        (T.X.F.ev_LL_g (S := CAt σ) e i j y.1 hh)
    have h4 : chr (-e) (T.X.F.TAt (S := CAt σ) i j y.1 hh) * chr e (T.X.F.TAt (S := CAt σ) i j y.1 hh) = 1 := by
      rw [← chr_add, neg_add_cancel, chr_zero]
    rw [h1, chr_mul] at h2
    show v i y.1 = _ * v j y.1
    rw [h3]
    refine mul_left_cancel₀ (chr_ne_zero e t') ?_
    linear_combination (chr (-e) (T.X.F.TAt (S := CAt σ) i j y.1 hh)) * h2 - chr e t' * v i y.1 * h4
  · push Not at h
    show v i y.1 = _ * v j y.1
    rw [hv0 i y.1 (Or.inr h), hv0 j y.1 (Or.inr h), mul_zero]
end PositivityTheory.UnitarySelfGeneration.VuOnto
