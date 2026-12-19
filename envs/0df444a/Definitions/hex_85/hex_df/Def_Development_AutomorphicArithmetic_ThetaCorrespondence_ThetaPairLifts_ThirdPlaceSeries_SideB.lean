-- Prove2me | Definitions.hex_85.hex_df.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SideB
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SideB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T17:05:39.899742+00:00
-- url     : https://prove2.me/theorems/85df8545-52d9-5f0d-a709-e7d16222ba90
-- title:
--   Side B
-- statement:
--   Definitions and structural lemmas for Side B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SideB.lean

import Definitions.hex_43.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceSide
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_36.hex_37.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SideAAlt
import Definitions.hex_7a.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsTripleAtOfConj
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ringSpec_normalisedCharacter_eq
import Theorems.hex_c4.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ringSpec_normalisedCharacter_eq
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_02.hex_c3.Thm_Formalism_L2_S_del_eq
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_1c.hex_09.Thm_Formalism_QuantumDeterminants_GBasic_sig_inj
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_HeightCounting_FitTw_chiL
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9d.hex_eb.Thm_GlobalTheory_IrredSB_cover
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_70.hex_4c.Thm_GlobalTheory_MemLoc_FitsEx_chi_eq
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_Mem_R3_GoodSet_irr
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SeriesTie_CellTie_thU_empty
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_SeriesTie_ExportTie_delU_ine
import Theorems.hex_b2.hex_87.Thm_GlobalTheory_SeriesTie_ExportTie_thU_empty
import Theorems.hex_68.hex_76.Thm_GlobalTheory_ShFam_UnfFam_U_eq
import Theorems.hex_68.hex_48.Thm_GlobalTheory_SplitHeckeAdj_chi_eq
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_06.hex_e8.Thm_GlobalTheory_Triple_IsGaloisTripleWithReduction_hEig_zero
import Theorems.hex_7b.hex_dd.Thm_GlobalTheory_Triple_IsTripleWith_hEig_zero
import Theorems.hex_0a.hex_1a.Thm_GlobalTheory_UT_SymFrame_eta_eq
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_79.hex_1a.Thm_GlobalTheory_UnivCharIne_delU_ine
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_42.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_irr
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_62.hex_c5.Thm_UpperTheory_GalN_RelA_tw
import Theorems.hex_18.hex_47.Thm_UpperTheory_GalN_RelW_tw
import Theorems.hex_78.hex_ba.Thm_UpperTheory_GalN_Spl_tw
import Theorems.hex_5a.hex_6f.Thm_UpperTheory_GalS_NcW_tw
import Theorems.hex_70.hex_74.Thm_UpperTheory_GalS_RelW_tw
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.HeightCounting GlobalTheory.Mem.R3.Tr
noncomputable section
namespace GlobalTheory.LayerMove
set_option maxHeartbeats 4000000
variable {D : D7} (m : Mv D) {hL : _root_.UpperTheory.Zero.LLC.RecTExists}
def Mv.sideB_alt {cf : CharFrame D} {jE : D.host.E →+* Qb} {A : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding D cf jE} {low Pq S hk eig θ} (x : SideB D cf A.row low Pq S hk eig θ) : SideB m.D (m.cf cf) (m.sideA_alt A).row low Pq S hk eig θ := @_root_.GlobalTheory.HeightCounting.SideB.mk (_) (_) (_) (_) (_) (_) (_) (_) (_)
    (twF := @_root_.GlobalTheory.HeightCounting.TwFrameC.mk (_)
      (K0 := (by with_unfolding_all exact (x.twF.K0 :)))
      (eO0 := (by with_unfolding_all exact (x.twF.eO0 :)))
      (j0 := (by with_unfolding_all exact (x.twF.j0 :)))
      (Lw := (by with_unfolding_all exact (x.twF.Lw :)))
      (eO := (by with_unfolding_all exact (x.twF.eO :)))
      (eOk := (by with_unfolding_all exact (x.twF.eOk :)))
      (iCq := (by with_unfolding_all exact (x.twF.iCq :)))
      (S0x := (by with_unfolding_all exact (x.twF.S0x :))))
    (tw := @_root_.GlobalTheory.HeightCounting.TwistFrameLowIndexCompatibility.mk (_) (_) (_)
      (pl_emb := (by with_unfolding_all exact (x.tw.pl_emb :)))
      (ringSpec_baseIntegersEquiv_algebraMap := (by with_unfolding_all exact (x.tw.ringSpec_baseIntegersEquiv_algebraMap :)))
      (ringSpec_baseEmbedding_compatible := (by with_unfolding_all exact (x.tw.ringSpec_baseEmbedding_compatible :)))
      (eO_alg := (by with_unfolding_all exact (x.tw.eO_alg :)))
      (eOk_alg := (by with_unfolding_all exact (x.tw.eOk_alg :)))
      (mu_g := (by with_unfolding_all exact (x.tw.mu_g :)))
      (hk_split := (by with_unfolding_all exact (x.tw.hk_split :)))
      (ringSpec_excludedPlaces_eq := (by with_unfolding_all exact (x.tw.ringSpec_excludedPlaces_eq :)))
      (concreteTwistFrame_extraExcludedPlaces_conj := (by with_unfolding_all exact (x.tw.concreteTwistFrame_extraExcludedPlaces_conj :)))
      (B_range := (by with_unfolding_all exact (x.tw.B_range :)))
      (sig_inj := (by with_unfolding_all exact (x.tw.sig_inj :)))
      (qs_pos := (by with_unfolding_all exact (x.tw.qs_pos :)))
      (concreteTwistFrame_extraExcluded_over_smallPrimes := (by with_unfolding_all exact (x.tw.concreteTwistFrame_extraExcluded_over_smallPrimes :))))
    (cover := (by with_unfolding_all exact (x.cover :)))
    (chiD := @_root_.Formalism.L2.NC.NChiData.mk (_)
      (mu0 := (by with_unfolding_all exact (x.chiD.mu0 :)))
      (etaT := (by with_unfolding_all exact (x.chiD.etaT :)))
      (del := (by with_unfolding_all exact (x.chiD.del :)))
      (psi := (by with_unfolding_all exact (x.chiD.psi :)))
      (chiI := (by with_unfolding_all exact (x.chiD.chiI :)))
      (embO := (by with_unfolding_all exact (x.chiD.embO :))))
    (chi := @_root_.Formalism.L2.NC.NormalizedCharacterCompatibility.mk (_) (_)
      (psi := (by with_unfolding_all exact (x.chi.psi :)))
      (del_fix := (by with_unfolding_all exact (x.chi.del_fix :)))
      (delta := (by with_unfolding_all exact (x.chi.delta :)))
      (chi1 := (by with_unfolding_all exact (x.chi.chi1 :)))
      (ringSpec_sidedEmbedding_fixedField := (by with_unfolding_all exact (x.chi.ringSpec_sidedEmbedding_fixedField :)))
      (etaT_unr := (by with_unfolding_all exact (x.chi.etaT_unr :)))
      (etaT_inf := (by with_unfolding_all exact (x.chi.etaT_inf :)))
      (lamG := (by with_unfolding_all exact (x.chi.lamG :))))
    (eta_eq := (by with_unfolding_all exact (x.eta_eq :)))
    (ringSpec_normalisedCharacter_eq := (by with_unfolding_all exact (x.ringSpec_normalisedCharacter_eq :)))
    (del_eq := (by with_unfolding_all exact (x.del_eq :)))
    (iCq_embO := (by with_unfolding_all exact (x.iCq_embO :)))
    (embO_star := (by with_unfolding_all exact (x.embO_star :)))
    (deltaRead := (by with_unfolding_all exact (x.deltaRead :)))
    (exp := @_root_.Formalism.L2.NExpTied.mk (_)
      (U_eq := (by with_unfolding_all exact (x.exp.U_eq :)))
      (psiU_gen := (by with_unfolding_all exact (x.exp.psiU_gen :)))
      (psiU_side := (by with_unfolding_all exact (x.exp.psiU_side :)))
      (psiU_xi := (by with_unfolding_all exact (x.exp.psiU_xi :)))
      (delU_cont := (by with_unfolding_all exact (x.exp.delU_cont :)))
      (delU_ine := (by with_unfolding_all exact (x.exp.delU_ine :)))
      (thU_empty := (by with_unfolding_all exact (x.exp.thU_empty :)))
      (sgnT := (by with_unfolding_all exact (x.exp.sgnT :)))
      (sgnT_one := (by with_unfolding_all exact (x.exp.sgnT_one :)))
      (Wt := (by with_unfolding_all exact (x.exp.Wt :)))
      (acgWt := (by with_unfolding_all exact (x.exp.acgWt :)))
      (modWt := (by with_unfolding_all exact (x.exp.modWt :)))
      (fdWt := (by with_unfolding_all exact (x.exp.fdWt :)))
      (rhoW := (by with_unfolding_all exact (x.exp.rhoW :)))
      (rhoW_irr := (by with_unfolding_all exact (x.exp.rhoW_irr :)))
      (rhoW_alg := (by with_unfolding_all exact (x.exp.rhoW_alg :)))
      (tauG := (by with_unfolding_all exact (x.exp.tauG :)))
      (sgnG := (by with_unfolding_all exact (x.exp.sgnG :)))
      (sgnG_one := (by with_unfolding_all exact (x.exp.sgnG_one :)))
      (tau_galois_first_character := (by with_unfolding_all exact (x.exp.tau_galois_first_character :)))
      (mtV := @fun x1 => @fun x2 => @fun x3 => @fun x4 => @fun x5 => @fun x6 => @fun x7 => @fun x8 => @fun x9 => @_root_.Formalism.L2.NX.MtVReal.mk (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
        (W := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).W : _)))
        (acg := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).acg : _)))
        (mod := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).mod : _)))
        (fd := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).fd : _)))
        (ρ := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).ρ : _)))
        (irr := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).irr : _)))
        (alg := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).alg : _)))
        (bc := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).bc : _)))
        (J := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).J : _)))
        (χ := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).χ : _)))
        (J_open := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).J_open : _)))
        (hyp := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).hyp : _)))
        (QP := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP : _)))
        (QP_sub := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP_sub : _)))
        (QP_cover := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP_cover : _)))
        (QP_nconj := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP_nconj : _)))
        (DP := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP : _)))
        (DP_sub := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP_sub : _)))
        (DP_cover := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP_cover : _)))
        (DP_nconj := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP_nconj : _)))
        (sp := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).sp : _)))
        (sp_w := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).sp_w : _)))
        (redG := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).redG : _)))
        (J_mem := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).J_mem : _)))
        (chi_eq := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).chi_eq : _)))
        (real := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) x.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).real : _))))
      (rhoW_hw := (by with_unfolding_all exact (x.exp.rhoW_hw :)))
      (rhoW_wt := (by with_unfolding_all exact (x.exp.rhoW_wt :))))
    (pq := (by with_unfolding_all exact (x.pq :)))
    (psiU := (by with_unfolding_all exact (x.psiU :)))
    (rho := (by with_unfolding_all exact (x.rho :)))
    (chiL := (by with_unfolding_all exact (x.chiL :)))
    (hs := (by with_unfolding_all exact (x.hs :)))
    (eF := (by with_unfolding_all exact (x.eF :)))
    (bsup := (by with_unfolding_all exact (x.bsup :)))
    (act := (by with_unfolding_all exact (x.act :)))
    (cHk := (by with_unfolding_all exact (x.cHk :)))
    (hkEq := (by with_unfolding_all exact (x.hkEq :)))
    (cHk_del := (by with_unfolding_all exact (x.cHk_del :)))
    (hk_emb := (by with_unfolding_all exact (x.hk_emb :)))
    (sigSpan := (by with_unfolding_all exact (x.sigSpan :)))
    (rowS := (by with_unfolding_all exact (x.rowS :)))
    (rowS_eig := (by with_unfolding_all exact (x.rowS_eig :)))
    (hEig_zero := (by with_unfolding_all exact (x.hEig_zero :)))
    (rhoS := (by with_unfolding_all exact (x.rhoS :)))
section
end
section
end
end GlobalTheory.LayerMove
end
end


