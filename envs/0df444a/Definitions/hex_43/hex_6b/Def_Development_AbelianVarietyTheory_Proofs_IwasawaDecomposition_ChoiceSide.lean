-- Prove2me | Definitions.hex_43.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceSide
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceSide
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T13:03:02.413186+00:00
-- url     : https://prove2.me/theorems/436be2a9-1ebd-571c-93a8-ab2d4dbc4100
-- title:
--   Choice Side
-- statement:
--   Definitions and structural lemmas for Choice Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChoiceSide.lean

import Mathlib
import Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtSame
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_22.hex_62.Thm_Formalism_FG_FormalGroupCoefficients_comm
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_2f.hex_00.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_psi_eq
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx1_ec
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_29.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ringSpec_normalisedCharacter_eq
import Theorems.hex_c4.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ringSpec_normalisedCharacter_eq
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_ab.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx3_ks
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_cc.hex_6e.Thm_Formalism_L2_NChoiceTied_Q_eq
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_02.hex_c3.Thm_Formalism_L2_S_del_eq
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_1c.hex_09.Thm_Formalism_QuantumDeterminants_GBasic_sig_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_ActValues_psi_eq
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_ParLaws_unr_iff
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_82.hex_55.Thm_GlobalTheory_Ex_FamVal_psi_eq
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_8d.hex_a4.Thm_GlobalTheory_GLq_Label_lab_eq
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_KeyFam_GeomInt_away
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_Mem_R3_GoodSet_irr
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_76.hex_74.Thm_GlobalTheory_QNormal_IntV_zero
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SeriesTie_CellTie_thU_empty
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_SeriesTie_ExportTie_delU_ine
import Theorems.hex_b2.hex_87.Thm_GlobalTheory_SeriesTie_ExportTie_thU_empty
import Theorems.hex_68.hex_76.Thm_GlobalTheory_ShFam_UnfFam_U_eq
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_SpreadGeneric_Near_away
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_0a.hex_1a.Thm_GlobalTheory_UT_SymFrame_eta_eq
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_79.hex_1a.Thm_GlobalTheory_UnivCharIne_delU_ine
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_42.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_irr
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_6a.hex_84.Thm_ReciprocityTheory_ReducedBases_T2_Q_eq
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.HeightCounting GlobalTheory.Mem.R3.Tr
noncomputable section
namespace GlobalTheory.LayerMove
set_option maxHeartbeats 4000000
variable {D : D7} (m : Mv D) {hL : GlobalTheory.Published.LocalLanglandsGL}
def Mv.sideA {cf : CharFrame D} {jE : D.host.E →+* Qb} (A : SideA D cf jE) : SideA m.D (m.cf cf) jE := @_root_.GlobalTheory.HeightCounting.SideA.mk (_) (_) (_)
    (bare := (A.bare))
    (wdT := (A.wdT))
    (lab := (A.lab))
    (chr := @_root_.GlobalTheory.HeightCounting.CharSide.mk (_) (_)
      (e1 := (A.chr.e1))
      (unr_iff := (A.chr.unr_iff))
      (frob := (A.chr.frob))
      (tw := (A.chr.tw))
      (infG := (A.chr.infG))
      (csd := (A.chr.csd))
      (etaT := (A.chr.etaT))
      (etaTinv := (A.chr.etaTinv))
      (plGw := (A.chr.plGw)))
    (row := @_root_.GlobalTheory.HeightCounting.RowSide.mk (_)
      (locR := (A.row.locR))
      (satR := (A.row.satR))
      (lab_eq := (A.row.lab_eq)))
    (pl := @_root_.GlobalTheory.HeightCounting.PlSide.mk (_)
      (ι := (A.pl.ι))
      (ι_w := (A.pl.ι_w))
      (plB := (A.pl.plB))
      (plB_eq := (A.pl.plB_eq))
      (plκ := (A.pl.plκ)))
    (iota := (A.iota))
    (wd := @_root_.GlobalTheory.HeightCounting.WDSide.mk (_) (_)
      (wdOf := (A.wd.wdOf))
      (wdOf_dim := (A.wd.wdOf_dim))
      (wdOf_unr := (A.wd.wdOf_unr))
      (wdOf_frob := (A.wd.wdOf_frob))
      (wdOf_ine := (A.wd.wdOf_ine))
      (wdOf_mono0 := (A.wd.wdOf_mono0))
      (IsCrysW := (A.wd.IsCrysW))
      (IsPotCrysW := (A.wd.IsPotCrysW))
      (IsdRW := (A.wd.IsdRW))
      (jumpsW := (A.wd.jumpsW))
      (wdOf_unrL := (A.wd.wdOf_unrL))
      (wdOf_mono0L := (A.wd.wdOf_mono0L))
      (away := (A.wd.away))
      (above := (A.wd.above))
      (loc := (A.wd.loc)))
    (grp := @_root_.GlobalTheory.HeightCounting.GrpSide.mk (_)
      (tA := (A.grp.tA))
      (tκ := (A.grp.tκ))
      (teichC_def := (A.grp.teichC_def))
      (ζ := (A.grp.ζ))
      (ζ_gen := (A.grp.ζ_gen))
      (O := (A.grp.O))
      (eSer_def := (A.grp.eSer_def))
      (kv := (A.grp.kv))
      (tg_tame := (A.grp.tg_tame))
      (O_equiv := (A.grp.O_equiv))
      (O_tw := (A.grp.O_tw)))
    (par := @_root_.GlobalTheory.HeightCounting.ParSide.mk (_) (_)
      (eM := (A.par.eM))
      (eM_K := (A.par.eM_K))
      (eP := (A.par.eP))
      (locPar_def := (A.par.locPar_def)))
    (au := @_root_.GlobalTheory.HeightCounting.AUSide.mk (_)
      (cls := (A.au.cls))
      (surj := (A.au.surj))
      (iso := (A.au.iso))
      (mult := (A.au.mult))
      (sph := (A.au.sph))
      (sat := (A.au.sat))
      (clsWt := (A.au.clsWt))
      (surjWt := (A.au.surjWt))
      (isoWt := (A.au.isoWt))
      (wt := (A.au.wt))
      (infW := (A.au.infW))
      (locUnr := (A.au.locUnr))
      (locPol := (A.au.locPol)))
    (chiT := (A.chiT))
def Mv.cg {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : SideA D cf jE} (x : CGTrue hL D A.wdT) : CGTrue hL m.D (m.sideA A).wdT := @_root_.GlobalTheory.HeightCounting.CGTrue.mk (_) (_) (_)
    (e := (x.e))
    (surj := (x.surj))
    (zero := (x.zero))
    (loc := (x.loc))
    (tw := (x.tw))
    (inf := (x.inf))
    (csd := (x.csd))
theorem Mv.row {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : SideA D cf jE} {rep} (x : RowTrue hL D rep (fun σ w ↦ (A.wdT.e w) (A.row.locR σ w)) A.row.satR) : RowTrue hL m.D rep (fun σ w ↦ ((m.sideA A).wdT.e w) ((m.sideA A).row.locR σ w)) (m.sideA A).row.satR := (x)
def Mv.sideB {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : SideA D cf jE} {low Pq S hk eig θ} (x : SideB D cf A.row low Pq S hk eig θ) : SideB m.D (m.cf cf) (m.sideA A).row low Pq S hk eig θ := @_root_.GlobalTheory.HeightCounting.SideB.mk (_) (_) (_) (_) (_) (_) (_) (_) (_)
    (twF := @_root_.GlobalTheory.HeightCounting.TwFrameC.mk (_)
      (K0 := (x.twF.K0))
      (eO0 := (x.twF.eO0))
      (j0 := (x.twF.j0))
      (Lw := (x.twF.Lw))
      (eO := (x.twF.eO))
      (eOk := (x.twF.eOk))
      (iCq := (x.twF.iCq))
      (S0x := (x.twF.S0x)))
    (tw := @_root_.GlobalTheory.HeightCounting.TwistFrameLowIndexCompatibility.mk (_) (_) (_)
      (pl_emb := (x.tw.pl_emb))
      (ringSpec_baseIntegersEquiv_algebraMap := (x.tw.ringSpec_baseIntegersEquiv_algebraMap))
      (ringSpec_baseEmbedding_compatible := (x.tw.ringSpec_baseEmbedding_compatible))
      (eO_alg := (x.tw.eO_alg))
      (eOk_alg := (x.tw.eOk_alg))
      (mu_g := (x.tw.mu_g))
      (hk_split := (x.tw.hk_split))
      (ringSpec_excludedPlaces_eq := (x.tw.ringSpec_excludedPlaces_eq))
      (concreteTwistFrame_extraExcludedPlaces_conj := (x.tw.concreteTwistFrame_extraExcludedPlaces_conj))
      (B_range := (x.tw.B_range))
      (sig_inj := (x.tw.sig_inj))
      (qs_pos := (x.tw.qs_pos))
      (concreteTwistFrame_extraExcluded_over_smallPrimes := (x.tw.concreteTwistFrame_extraExcluded_over_smallPrimes)))
    (cover := (x.cover))
    (chiD := @_root_.Formalism.L2.NC.NChiData.mk (_)
      (mu0 := (x.chiD.mu0))
      (etaT := (x.chiD.etaT))
      (del := (x.chiD.del))
      (psi := (x.chiD.psi))
      (chiI := (x.chiD.chiI))
      (embO := (x.chiD.embO)))
    (chi := @_root_.Formalism.L2.NC.NormalizedCharacterCompatibility.mk (_) (_)
      (psi := (x.chi.psi))
      (del_fix := (x.chi.del_fix))
      (delta := (x.chi.delta))
      (chi1 := (x.chi.chi1))
      (ringSpec_sidedEmbedding_fixedField := (x.chi.ringSpec_sidedEmbedding_fixedField))
      (etaT_unr := (x.chi.etaT_unr))
      (etaT_inf := (x.chi.etaT_inf))
      (lamG := (x.chi.lamG)))
    (eta_eq := (x.eta_eq))
    (ringSpec_normalisedCharacter_eq := (x.ringSpec_normalisedCharacter_eq))
    (del_eq := (x.del_eq))
    (iCq_embO := (x.iCq_embO))
    (embO_star := (x.embO_star))
    (deltaRead := (x.deltaRead))
    (exp := @_root_.Formalism.L2.NExpTied.mk (_)
      (U_eq := (x.exp.U_eq))
      (psiU_gen := (x.exp.psiU_gen))
      (psiU_side := (x.exp.psiU_side))
      (psiU_xi := (x.exp.psiU_xi))
      (delU_cont := (x.exp.delU_cont))
      (delU_ine := (x.exp.delU_ine))
      (thU_empty := (x.exp.thU_empty))
      (sgnT := (x.exp.sgnT))
      (sgnT_one := (x.exp.sgnT_one))
      (Wt := (x.exp.Wt))
      (acgWt := (x.exp.acgWt))
      (modWt := (x.exp.modWt))
      (fdWt := (x.exp.fdWt))
      (rhoW := (x.exp.rhoW))
      (rhoW_irr := (x.exp.rhoW_irr))
      (rhoW_alg := (x.exp.rhoW_alg))
      (tauG := (x.exp.tauG))
      (sgnG := (x.exp.sgnG))
      (sgnG_one := (x.exp.sgnG_one))
      (tau_galois_first_character := (x.exp.tau_galois_first_character))
      (mtV := @fun x1 => @fun x2 => @fun x3 => @fun x4 => @fun x5 => @fun x6 => @fun x7 => @fun x8 => @fun x9 => @_root_.Formalism.L2.NX.MtVReal.mk (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
        (W := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).W))
        (acg := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).acg))
        (mod := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).mod))
        (fd := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).fd))
        (ρ := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).ρ))
        (irr := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).irr))
        (alg := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).alg))
        (bc := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).bc))
        (J := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).J))
        (χ := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).χ))
        (J_open := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).J_open))
        (hyp := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).hyp))
        (QP := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).QP))
        (QP_sub := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).QP_sub))
        (QP_cover := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).QP_cover))
        (QP_nconj := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).QP_nconj))
        (DP := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).DP))
        (DP_sub := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).DP_sub))
        (DP_cover := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).DP_cover))
        (DP_nconj := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).DP_nconj))
        (sp := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).sp))
        (sp_w := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).sp_w))
        (redG := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).redG))
        (J_mem := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).J_mem))
        (chi_eq := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).chi_eq))
        (real := ((x.exp.mtV x1 x2 x3 x4 x5 x6 x7 x8 x9).real)))
      (rhoW_hw := (x.exp.rhoW_hw))
      (rhoW_wt := (x.exp.rhoW_wt)))
    (pq := (x.pq))
    (psiU := (x.psiU))
    (rho := (x.rho))
    (chiL := (x.chiL))
    (hs := (x.hs))
    (eF := (x.eF))
    (bsup := (x.bsup))
    (act := (x.act))
    (cHk := (x.cHk))
    (hkEq := (x.hkEq))
    (cHk_del := (x.cHk_del))
    (hk_emb := (x.hk_emb))
    (sigSpan := (x.sigSpan))
    (rowS := (x.rowS))
    (rowS_eig := (x.rowS_eig))
    (hEig_zero := (x.hEig_zero))
    (rhoS := (x.rhoS))
section
variable {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : SideA D cf jE} {M : Formalism.L2.MtFam D} {C : NChoice D} {tp : TupTied D cf C}
def Mv.ndSpec {big} {L : LocAll (lay0 D)} (x : NdSpec A.pl M C big L.X L.T) : NdSpec (m.sideA A).pl (m.mt M) (m.ch C) big (m.loc L).X (m.loc L).T := @_root_.GlobalTheory.HeightCounting.NdSpec.mk (_) (_) (_) (_) (_) (_) (_)
    (iq := (x.iq))
    (iq_alg := (x.iq_alg))
    (iq_LL := (x.iq_LL))
    (iq_big := (x.iq_big))
    (B := @_root_.Formalism.L2.NLocBase.mk (_) (_)
      (Oc := (x.B.Oc))
      (ringOc := (x.B.ringOc))
      (domOc := (x.B.domOc))
      (dvrOc := (x.B.dvrOc))
      (ec := (x.B.ec))
      (ec_w := (x.B.ec_w))
      (V := (x.B.V))
      (acgV := (x.B.acgV))
      (modV := (x.B.modV))
      (modVO := (x.B.modVO))
      (towV := (x.B.towV))
      (iV := (x.B.iV))
      (iV_basis := (x.B.iV_basis))
      (Qc := (x.B.Qc))
      (hL := (x.B.hL))
      (hL_def := (x.B.hL_def))
      (hK := (x.B.hK))
      (hK_def := (x.B.hK_def))
      (split := (x.B.split))
      (Qc_over := (x.B.Qc_over))
      (Qc_conj := (x.B.Qc_conj)))
    (Q_eq := (x.Q_eq))
    (mx := (x.mx))
    (mx_max := (x.mx_max))
    (mx_inj := (x.mx_inj))
    (mx_all := (x.mx_all))
    (phO := (x.phO))
    (phK := (x.phK))
    (phK_alg := (x.phK_alg))
    (phK_emb := (x.phK_emb))
    (Psi := (x.Psi))
    (Psi_inj := (x.Psi_inj))
    (Psi_range := (x.Psi_range))
    (Psi_pr := (x.Psi_pr))
    (ptX := (x.ptX))
    (ptX_hT := (x.ptX_hT))
    (iotaC := (x.iotaC))
    (iotaC_coh := (x.iotaC_coh))
    (Qc_eq := (x.Qc_eq))
    (std := (x.std))
    (act_hK := (x.act_hK))
    (twOf_eq := (x.twOf_eq))
    (twSide_eq := (x.twSide_eq))
    (psi_eq := (x.psi_eq))
    (twO_alg := (x.twO_alg))
    (tw_reads := (x.tw_reads))
    (heckeLoc_gamma_places := (x.heckeLoc_gamma_places))
    (nbr := (x.nbr))
    (nbr_ind := (x.nbr_ind))
    (self_good := (x.self_good))
    (nbr_iq := (x.nbr_iq))
    (bj := (x.bj))
    (bj_span := (x.bj_span))
    (bj_rel := (x.bj_rel))
def Mv.autSpec {big} {L : LocAll (lay0 D)} {Sp : NdSpec A.pl M C big L.X L.T} (x : AutSpec A M tp.tup Sp.iq L.Y L.C) : AutSpec (m.sideA A) (m.mt M) (m.tp tp).tup (m.ndSpec Sp).iq (m.loc L).Y (m.loc L).C := @_root_.GlobalTheory.HeightCounting.AutSpec.mk (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
    (iotaQ := (x.iotaQ))
    (iotaQC := (x.iotaQC))
    (kFbar := (x.kFbar))
    (locW := (x.locW))
    (satW := (x.satW))
    (wdOf := (x.wdOf))
    (muC := (x.muC))
    (S := (x.S))
    (irr := (x.irr))
    (inj := (x.inj))
    (surj := (x.surj))
    (typeV := (x.typeV))
    (ptV := (x.ptV))
    (emb := (x.emb))
def Mv.ratIn {S} (x : RatIn D S) : RatIn m.D S := @_root_.GlobalTheory.HeightCounting.RatIn.mk (_) (_)
    (Sb := (x.Sb))
    (rho := (x.rho))
    (chi := (x.chi))
    (ks := (x.ks))
    (fd := (x.fd))
    (mk_fg := (x.mk_fg))
    (hL := (x.hL))
    (hs := (x.hs))
    (hL_zero := (x.hL_zero))
    (θ := (x.θ))
    (θ_ne := (x.θ_ne))
    (eig := (x.eig))
    (span := (x.span))
    (hL_int := (x.hL_int))
end
def Mv.host (x : HostTied D) : HostTied m.D := @_root_.Formalism.L2.Host.HostTied.mk (_)
    (fr := (x.fr))
    (jLL := (x.jLL))
    (embLL := (x.embLL))
section
variable {cf : CharFrame D} {C : NChoice D} {tp : TupTied D cf C}
def Mv.chrN (x : NCharTied D cf C tp) : NCharTied m.D (m.cf cf) (m.ch C) (m.tp tp) := @_root_.Formalism.L2.Host.NCharTied.mk (_) (_) (_) (_)
    (e1 := (x.e1))
    (unr_iff := (x.unr_iff))
    (frob := (x.frob))
    (tw := (x.tw))
    (infG := (x.infG))
    (csd := (x.csd))
    (muC := (x.muC))
    (etaT := (x.etaT))
    (etaTinv := (x.etaTinv))
    (plGw := (x.plGw))
def Mv.omFrame (x : Formalism.L2.OmFrame D) : Formalism.L2.OmFrame m.D := @_root_.Formalism.L2.OmFrame.mk (_)
    (jE := (x.jE))
    (eOm := (x.eOm))
    (comm := (x.comm))
end
end GlobalTheory.LayerMove
end


