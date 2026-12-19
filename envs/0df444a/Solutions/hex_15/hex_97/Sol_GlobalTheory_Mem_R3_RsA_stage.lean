-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RsA.stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T13:09:51.471869+00:00
-- url     : https://prove2.me/submissions/3a74bbce-39e1-43f3-a516-c09afe40ca81

import Mathlib
import Definitions.hex_fd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicReadingDefiniteFormsGivenCoefficientStatement
import Definitions.hex_f9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseCoefficientSpacesIsometricMapsStatement
import Definitions.hex_76.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeedAtReadingKeeping
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEmbOfRangeLe
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReferenceTupleLiftFormsPassToCoeffEnlargement
import Definitions.hex_7d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseWeightEqForcedLiftWeightStatement
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Forms
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CrdOver
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RSideA
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_b1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteFormsReadingResetBaseEnlargement
import Theorems.hex_cb.hex_05.Thm_GlobalTheory_Mem_R3_RsA_newR_clauses
import Theorems.hex_35.hex_86.Thm_GlobalTheory_Mem_R3_RsA_vv_cast_map
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_inj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f5.hex_0b.Thm_GlobalTheory_T_baseWeight_eq_forcedLiftWeight
import Theorems.hex_29.hex_8a.Thm_GlobalTheory_T_exists_adelicReading_definiteForms_given_coefficients
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_ThetaMove_Full_inf
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RsA
open Formalism.IndefR.Mult Formalism.IndefR.Datum
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000
namespace GlobalTheory.Mem.R3.RsA
theorem _root_.solution {B' : Base} {f' : Fr B'.toPre} {T' : TwDat B'} {w' : ColW B' f' T'} {Z' : w'.Lt} {hX' : B'.fields.Ok} {Wt' : Set B'.places.Pl}
    (hV : ∀ i, Seed.FrmC.StdLat (Vc (w'.st Z').toD7 i)) (hXl : Seed.FrmC.StdLat (w'.st Z').toD7.sp.X') (hval : ValsIn w'.I)
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks (w'.st Z').toD7.what₂.LL] {Xg : Finset (Gc B' w'.px → B'.LL)} {tr : TrI B' w'.px}
    (R : RealDat3 (w'.st Z').toD7 (famR (w'.st Z') w'.I hX' (usedOf w'.I T' Wt') Xg tr) Ks)
    (cG : G0 R.Pg (w'.st Z').toD7.R.r ≃* G0g (w'.st Z').toD7.nd) (hK : Kept T' w' Z' hX' Wt' R cG)
    (ΛY : type_of% R.ΛY) (ΛV : type_of% R.ΛV) (ΛW : type_of% R.ΛW) (βY : type_of% R.βY) (βW : type_of% R.βW)
    (hY : ∀ j, j < (w'.st Z').toD7.R.m → IsSDFrame (Yc (w'.st Z').toD7 j) (βY j) (ΛY j) ((w'.st Z').toD7.host.g 0 * (w'.st Z').toD7.host.g 1))
    (hV' : ∀ i, IsSDFrame (Vc (w'.st Z').toD7 i) (R.βV i) (ΛV i) 1) (hW : ∀ i, IsSDFrame (Wc (w'.st Z').toD7 i) (βW i) (ΛW i) 1)
    (hfr : Seed.Frm.FramesExistDiagonal (w'.st Z').toD7 R.Pg → Seed.Frm.NormalFrameConditionsDiagonal R.Pg βY βW)
    (cV : ∀ i, CoefA (Vc (w'.st Z').toD7 i))
    (c0L : ∀ i : Fin (w'.st Z').toD7.R.m, VV (w'.st Z').toD7.what₂.LL (fun τ => Bridge.lamLdef (Vc (w'.st Z').toD7 i).rank ((i : ℕ) + 1) τ) →ₛₗ[(w'.st Z').toD7.what₂.embLL] (cV i).W)
    (h1 : ∀ i, (cV i).Is) (h2 : ∀ i, Bridge.CoefMapTie (Vc (w'.st Z').toD7 i) (cV i).coef (c0L i) (rhoVr (labLL (w'.st Z').toD7) _))
    (h3 : ∀ i x y, inner ℂ (c0L i x) (c0L i y) = (w'.st Z').toD7.what₂.embLL (pairVr (labLL (w'.st Z').toD7) _
      (if (w'.st Z').toD7.sp.Vneg ((i : ℕ) + 1) then -(Vc (w'.st Z').toD7 i).gram else (Vc (w'.st Z').toD7 i).gram) x y)) :
    ∃ (cX : _) (pl : _) (Sb : _) (Bd : _) (plI : _) (SF : _) (prX : _),
      Kept T' w' Z' hX' Wt' (newR R (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG cX cV pl Sb Bd plI SF prX) cG ∧ Sb = R.Pg ∧
      ∀ (i : Fin (w'.st Z').toD7.R.m) (t : TupU w'.I (usedOf w'.I T' Wt'))
        (ok : (Formalism.L2.Col.mtKGSD (Pr := B'.primes w'.px) B'.wts w'.I.Ch w'.I.sel t.1 ((i : ℕ) + 1)).Ok)
        (φ : (Formalism.L2.Col.mtKGSD (Pr := B'.primes w'.px) B'.wts w'.I.Ch w'.I.sel t.1 ((i : ℕ) + 1)).EqFun) (h : Bridge.Gf (Vc (w'.st Z').toD7 i)),
        ∃ v', Bd.jL i t ((by with_unfolding_all exact ((Formalism.L2.Col.mtKGSD (Pr := B'.primes w'.px) B'.wts w'.I.Ch w'.I.sel t.1 ((i : ℕ) + 1)).res ok φ :))) h = c0L i v' ∧
          HEq (MvPolynomial.map (w'.st Z').toD7.what₂.embLL v'.1)
            (MvPolynomial.map (B'.embLL : B'.fields.K →+* ℂ) (φ.1 (LiftBrg.ptL (w'.st Z') w'.I (usedOf w'.I T' Wt') i t 1 1 h)).1) := by
  have hLev := hK.1
  have h4 := hLev.is
  have hL1 : LevOf (w'.st Z') w'.I (usedOf w'.I T' Wt') (newL R.toLevCh ΛY ΛV ΛW βY βW) :=
    ⟨⟨h4.mu0, h4.eta, h4.xi, h4.xi_inj, h4.xi_base, h4.xi_fin, h4.xi_triv, h4.xi_tame, h4.Pg, h4.Q_pl,
      h4.Q_off, h4.Q_de, h4.Q_ram, h4.chi, h4.xiR, hY, h4.βX, hV', hW⟩, hLev.C, hLev.xiH, hLev.Pg, hLev.Q, hLev.beta⟩
  have h0 := hK.2.2.2.2.2.1
  refine (GlobalTheory.T.exists_adelicReading_definiteForms_given_coefficients (w'.st Z') w'.px w'.I hX' (usedOf w'.I T' Wt') Xg tr (newL R.toLevCh ΛY ΛV ΛW βY βW) R.eG w'.ok hval hL1 hK.2.1
    hLev.beta.2 hLev.beta.1 hXl hV R.θ h0.inf R.MX cV c0L h1 h2 h3).elim fun cX h => h.elim fun pl h => h.elim fun Sb h =>
      h.elim fun Bd h => h.elim fun plI h => h.elim fun SF h => h.elim fun prX h => ?_
  have hc := newR_clauses R (face0 (w'.st Z') w'.I hX' (usedOf w'.I T' Wt') Xg tr) cG ΛY ΛV ΛW βY βW cX cV pl Sb Bd plI SF prX hL1.is h0
    hK.2.2.2.2.2.2.2.1 hK.2.2.2.2.2.2.2.2.2.1 hfr h.1 h1 h.2.1 h.2.2.1 h.2.2.2.1
  refine ⟨cX, pl, Sb, Bd, plI, SF, prX, ⟨hL1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.1.sb, fun i t ok φ g => ?_⟩
  refine (vv_cast_map (LiftBrg.rkEq (w'.st Z') i) (B'.wts.lamV ((i : ℕ) + 1))
      (fun τ => Bridge.lamLdef (D := (w'.st Z').toD7) (Vc (w'.st Z').toD7 i).rank ((i : ℕ) + 1) τ) (GlobalTheory.T.baseWeight_eq_forcedLiftWeight (w'.st Z') i) B'.embLL
      (φ.1 (LiftBrg.ptL (w'.st Z') w'.I (usedOf w'.I T' Wt') i t 1 1 g))).elim fun v' hv => ?_
  exact ⟨v', h.2.2.2.2.2.2 i t φ g v' hv.1, hv.2⟩
end GlobalTheory.Mem.R3.RsA
