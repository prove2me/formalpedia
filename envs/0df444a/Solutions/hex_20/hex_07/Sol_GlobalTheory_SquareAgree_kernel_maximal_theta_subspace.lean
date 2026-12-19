-- Prove2me | solution 1 for GlobalTheory.SquareAgree.kernel_maximal_theta_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T06:12:27.137367+00:00
-- url     : https://prove2.me/submissions/13ba304d-5a5c-486c-9b9d-6b691b7d56c5

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingMeasure
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_53.hex_65.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_SquareAgreeStabilizerCompactWeyl
import Definitions.hex_e4.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KerProjectionMaximalCompactStable
import Definitions.hex_7a.hex_4b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_LineKernelProjectionWeyl
import Definitions.hex_1e.hex_5b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WeilAlgebraicSubspaceKInftyStable
import Definitions.hex_25.hex_0d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WeilProjectionKInftyInvariant
import Definitions.hex_0b.hex_21.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLineVectorAnnihilation
import Definitions.hex_e0.hex_e6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FiniteAdelicStabilizerFixesKappa
import Definitions.hex_21.hex_e4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WeilLieAlgebraActionByLineDerivatives
import Definitions.hex_48.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingMeasureStatement
import Definitions.hex_b8.hex_c0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaSubspaceKernelMaximal
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_onto
import Theorems.hex_72.hex_92.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_IsBump_right
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_bb.hex_4c.Thm_GlobalTheory_KInvData_kapX_one
import Theorems.hex_5c.hex_95.Thm_GlobalTheory_KapXLine_kapX_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_0c.hex_96.Thm_GlobalTheory_RowTest_Choice_RealOK_inj
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_12.hex_7a.Thm_GlobalTheory_SquareAgree_CoinvPass_conjUInv_mem_GfC
import Theorems.hex_30.hex_68.Thm_GlobalTheory_SquareAgree_CoinvPass_isDatum_add
import Theorems.hex_3b.hex_12.Thm_GlobalTheory_SquareAgree_CoinvPass_isDatum_smul
import Theorems.hex_7d.hex_53.Thm_GlobalTheory_SquareAgree_CoinvPass_isDatum_sub
import Theorems.hex_a0.hex_de.Thm_GlobalTheory_SquareAgree_CoinvPass_isDatum_zero
import Theorems.hex_8b.hex_b7.Thm_GlobalTheory_T_eq_zero_of_thetaDistribution_heisenbergTranslates
import Theorems.hex_08.hex_cb.Thm_GlobalTheory_T_finite_adelic_stabilizer_fixes_kappa
import Theorems.hex_9f.hex_1b.Thm_GlobalTheory_T_line_kernel_projection_weyl
import Theorems.hex_a6.hex_ea.Thm_GlobalTheory_T_square_agree_kernel_compact_stable
import Theorems.hex_ec.hex_6b.Thm_GlobalTheory_T_square_agree_stabilizer_compact_weyl
import Theorems.hex_de.hex_99.Thm_GlobalTheory_T_theta_line_vector_annihilation
import Theorems.hex_95.hex_ed.Thm_GlobalTheory_T_transposeGramUnitary_surjective_finitePlaceSupported
import Theorems.hex_44.hex_61.Thm_GlobalTheory_T_weil_algebraic_subspace_kInfty_stable
import Theorems.hex_5c.hex_7a.Thm_GlobalTheory_T_weil_lie_algebra_action_by_line_derivatives
import Theorems.hex_ef.hex_42.Thm_GlobalTheory_T_weil_projection_kInfty_invariant
import Theorems.hex_ae.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_SignAntidiagonal_smul_mem__5661bbd89423
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_17.hex_a4.Thm_P2M_GlobalTheory_LocWeilAct_conjU_one__89304f1026a8
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_46.hex_e4.Thm_PositivityTheory_RgGu_NR_DerFin_base
import Theorems.hex_e2.hex_77.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_memK
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
namespace GlobalTheory.SquareAgree
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (W W₁ X : HSp D) (A : Fr W) (A₁ : Fr W₁)
    (B : Fr X) (α β : (AE D)ˣ →* Circle) (ν : Measure (GA D W)) (𝓕 : Set (GA D W)) (ν₁ : Measure (GA D W₁))
    (𝓕₁ : Set (GA D W₁)) (ωA : WRep W X) (ωB : WRep W₁ X) (e : Fin X.rank ≃ Fin (W.rank + W₁.rank))
    (Bs : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base D.host.F D.host.E) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo D.sp.cm.sig W.rank W₁.rank)
    (Xc : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars D.host.F D.host.E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Γ.V Γ.W)
    (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep D.sp.cm.sig Γ.V' Γ.W) (cA : Matrix (Fin W.rank) (Fin (W.rank + W₁.rank)) (AE D) ≃+ WO W X)
    (cB : Matrix (Fin W₁.rank) (Fin (W.rank + W₁.rank)) (AE D) ≃+ WO W₁ X),
    IsInfFam θ → IsTriple W W₁ X α β → IsOver ψ θ A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB →
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple Bs Γ Xc om om' →
    ∀ Pi rf rl p p', IsMatch ψ θ A A₁ B α β ωA ωB Pi rf rl p p' →
    ∃ K, GlobalTheory.CoinvKer.IsThetaSub om Bs.emb (algD Γ.M Bs.ψ Bs.emb) K ∧ K ≠ algD Γ.M Bs.ψ Bs.emb ∧
      (∀ N, GlobalTheory.CoinvKer.IsThetaSub om Bs.emb (algD Γ.M Bs.ψ Bs.emb) N → K ≤ N → N = K ∨ N = algD Γ.M Bs.ψ Bs.emb) ∧
      ∀ Φ ∈ algF ψ θ true A B, ∀ ΦD ∈ algD Γ.M Bs.ψ Bs.emb, IsDatum Γ.M ψ cA ΦD Φ → (ΦD ∈ K ↔ p Φ = 0) := by
  intro hP D ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT Pi rf rl p p' hm
  have hpsi := hO.psi
  subst hpsi
  have hstd : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd Bs.ψ := hT.base.std
  let dF : ((Fin W.rank × Fin (W.rank + W₁.rank) → AF D.host.F) → ℂ) → (WO W X → ℂ) :=
    fun ΦD x => GlobalTheory.WeilM.thetaSum D.host.F (Γ.M.co.rho Bs.ψ (cA.symm x) ΦD)
  have hdat : ∀ ΦD f, IsDatum Γ.M Bs.ψ cA ΦD f → f = dF ΦD := by
    intro ΦD f h
    funext x
    have := h.2 (cA.symm x)
    rw [AddEquiv.apply_symm_apply] at this
    exact this.symm
  have hdat' : ∀ ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)), IsDatum Γ.M Bs.ψ cA ΦD (dF ΦD) := by
    intro ΦD h
    refine ⟨h, fun u => ?_⟩
    show _ = GlobalTheory.WeilM.thetaSum D.host.F (Γ.M.co.rho Bs.ψ (cA.symm (cA u)) ΦD)
    rw [AddEquiv.symm_apply_apply]
  have hS : ∀ ΦD ∈ algD Γ.M Bs.ψ Bs.emb, ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)) := by
    intro ΦD h
    obtain ⟨_, _, hd⟩ := hO.algA' ΦD h
    exact hd.1
  have dF_sub : ∀ ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)),
      ∀ ΨD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)), dF (ΦD - ΨD) = dF ΦD - dF ΨD := by
    intro ΦD h ΨD h'
    exact (hdat _ _ (GlobalTheory.SquareAgree.CoinvPass.isDatum_sub hstd (hdat' ΦD h) (hdat' ΨD h'))).symm
  have dF_add : ∀ ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)),
      ∀ ΨD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)), dF (ΦD + ΨD) = dF ΦD + dF ΨD := by
    intro ΦD h ΨD h'
    exact (hdat _ _ (GlobalTheory.SquareAgree.CoinvPass.isDatum_add hstd (hdat' ΦD h) (hdat' ΨD h'))).symm
  have dF_smul : ∀ (c : ℂ), ∀ ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)),
      dF (c • ΦD) = c • dF ΦD := by
    intro c ΦD h
    exact (hdat _ _ (GlobalTheory.SquareAgree.CoinvPass.isDatum_smul c (hdat' ΦD h))).symm
  have dF_zero : dF 0 = 0 := (hdat _ _ GlobalTheory.SquareAgree.CoinvPass.isDatum_zero).symm
  have hAlgF : ∀ ΦD ∈ algD Γ.M Bs.ψ Bs.emb, dF ΦD ∈ algF Bs.ψ θ true A B := by
    intro ΦD h
    obtain ⟨Φ, hΦ, hd⟩ := hO.algA' ΦD h
    rw [← hdat _ _ hd]; exact hΦ
  have inj : ∀ ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)),
      ∀ ΨD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)), dF ΦD = dF ΨD → ΦD = ΨD := by
    intro ΦD h ΨD h' he
    have h0 := GlobalTheory.T.eq_zero_of_thetaDistribution_heisenbergTranslates Γ.M Bs.ψ hstd (ΦD - ΨD) (sub_mem h h') (fun u => by
      have := congrFun (dF_sub ΦD h ΨD h') (cA u)
      rw [he, sub_self] at this
      have e2 : dF (ΦD - ΨD) (cA u) = GlobalTheory.WeilM.thetaSum D.host.F (Γ.M.co.rho Bs.ψ u (ΦD - ΨD)) := by
        show GlobalTheory.WeilM.thetaSum D.host.F (Γ.M.co.rho Bs.ψ (cA.symm (cA u)) (ΦD - ΨD)) = _
        rw [AddEquiv.symm_apply_apply]
      rw [← e2, this]; rfl)
    exact sub_eq_zero.1 h0
  have toS : ∀ ΦD ∈ GlobalTheory.WeilM.schA D.host.F (Fin W.rank × Fin (W.rank + W₁.rank)), dF ΦD ∈ algF Bs.ψ θ true A B →
      ΦD ∈ algD Γ.M Bs.ψ Bs.emb := by
    intro ΦD h hF
    obtain ⟨ΨD, hΨ, hd⟩ := hO.algA _ hF
    rw [inj ΦD h ΨD (hS _ hΨ) (hdat _ _ hd)]
    exact hΨ
  have hWf : ∀ h' ∈ GfC X, ∀ ΦD ∈ algD Γ.M Bs.ψ Bs.emb, om (1, kapX X e hO.JX h') ΦD ∈ algD Γ.M Bs.ψ Bs.emb ∧
      dF (om (1, kapX X e hO.JX h') ΦD) = ωA (1, h') (dF ΦD) := by
    intro h' hh' ΦD hΦD
    have hd := hO.weilA ΦD (dF ΦD) (hdat' ΦD (hS _ hΦD)) 1 h'
    rw [GlobalTheory.LocWeilAct.conjU_one'] at hd
    have e1 := hdat _ _ hd
    refine ⟨toS _ hd.1 ?_, e1.symm⟩
    rw [← e1]
    exact hm.mapA.stabX.1 h' hh' _ (hAlgF _ hΦD)
  have hVf : ∀ g' ∈ GfC W, ∀ ΦD ∈ algD Γ.M Bs.ψ Bs.emb,
      om (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 hO.JW g', 1) ΦD ∈ algD Γ.M Bs.ψ Bs.emb ∧
      dF (om (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 hO.JW g', 1) ΦD) = ωA (g', 1) (dF ΦD) := by
    intro g' hg' ΦD hΦD
    have hd := hO.weilA ΦD (dF ΦD) (hdat' ΦD (hS _ hΦD)) g' 1
    rw [GlobalTheory.KapXLine.kapX_one] at hd
    have e1 := hdat _ _ hd
    refine ⟨toS _ hd.1 ?_, e1.symm⟩
    rw [← e1]
    exact hm.mapA.stabM.1 g' hg' _ (hAlgF _ hΦD)
  let K : Submodule ℂ ((Fin W.rank × Fin (W.rank + W₁.rank) → AF D.host.F) → ℂ) :=
    { carrier := {ΦD | ΦD ∈ algD Γ.M Bs.ψ Bs.emb ∧ p (dF ΦD) = 0}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨add_mem ha hb, ?_⟩
        rw [dF_add a (hS _ ha) b (hS _ hb), map_add, ha', hb', add_zero]
      zero_mem' := ⟨zero_mem _, by rw [dF_zero, map_zero]⟩
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        refine ⟨Submodule.smul_mem _ c ha, ?_⟩
        rw [dF_smul c a (hS _ ha), map_smul, ha', smul_zero] }
  have memK : ∀ ΦD, ΦD ∈ K ↔ ΦD ∈ algD Γ.M Bs.ψ Bs.emb ∧ p (dF ΦD) = 0 := fun _ => Iff.rfl
  refine ⟨K, ⟨⟨fun x hx => hx.1, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    rintro v h hh ΦD ⟨hΦD, hp0⟩
    obtain ⟨h', hh', rfl⟩ := GlobalTheory.T.transposeGramUnitary_surjective_finitePlaceSupported D X e Γ.W hO.JX v h hh
    obtain ⟨h1, h2⟩ := hWf h' hh' ΦD hΦD
    refine ⟨h1, ?_⟩
    rw [h2, hm.mapA.eqf h' hh' _ (hAlgF _ hΦD), hp0, map_zero]
  · rintro k hk ΦD ⟨hΦD, hp0⟩
    have h1 := _root_.GlobalTheory.T.square_agree_stabilizer_compact_weyl hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
      Pi rf rl p p' hm k hk ΦD hΦD
    exact ⟨h1, _root_.GlobalTheory.T.square_agree_kernel_compact_stable hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
      Pi rf rl p p' hm k hk ΦD hΦD _ _ (hdat' _ (hS _ hΦD)) (hdat' _ (hS _ h1)) hp0⟩
  · rintro γ hγ ΦD ⟨hΦD, hp0⟩ Φ₁ hΦ₁ hder
    exact ⟨hΦ₁, _root_.GlobalTheory.T.line_kernel_projection_weyl hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
      Pi rf rl p p' hm γ hγ ΦD hΦD Φ₁ hΦ₁ hder _ _ (hdat' _ (hS _ hΦD)) (hdat' _ (hS _ hΦ₁)) hp0⟩
  ·
    intro v g hg ΦD hΦD
    have hg' := GlobalTheory.SquareAgree.CoinvPass.conjUInv_mem_GfC W Γ.V 1 one_ne_zero hO.JW v g hg
    have eg : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.conjU W 1 hO.JW (GlobalTheory.ConjUTransport.conjUInv W 1 one_ne_zero hO.JW g) = g :=
      (GlobalTheory.ConjUTransport.conjEquiv W 1 one_ne_zero hO.JW).apply_symm_apply g
    obtain ⟨h1, h2⟩ := hVf _ hg' ΦD hΦD
    rw [eg] at h1 h2
    refine ⟨sub_mem h1 hΦD, ?_⟩
    rw [dF_sub _ (hS _ h1) _ (hS _ hΦD), map_sub, h2, hm.mapA.invf _ hg' _ (hAlgF _ hΦD), sub_self]
  · intro k hk ΦD hΦD
    have h1 := _root_.GlobalTheory.T.weil_algebraic_subspace_kInfty_stable hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
      Pi rf rl p p' hm k hk ΦD hΦD
    refine ⟨sub_mem h1 hΦD, ?_⟩
    rw [dF_sub _ (hS _ h1) _ (hS _ hΦD), map_sub,
      _root_.GlobalTheory.T.weil_projection_kInfty_invariant hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
        Pi rf rl p p' hm k hk ΦD hΦD _ _ (hdat' _ (hS _ hΦD)) (hdat' _ (hS _ h1)), sub_self]
  · intro γ hγ ΦD hΦD Φ₁ hΦ₁ hder
    exact ⟨hΦ₁, _root_.GlobalTheory.T.theta_line_vector_annihilation hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
      Pi rf rl p p' hm γ hγ ΦD hΦD Φ₁ hΦ₁ hder _ (hdat' _ (hS _ hΦ₁))⟩
  ·
    intro hK
    have hnt := hm.irred.1
    have : ∃ Φ ∈ algF Bs.ψ θ true A B, p Φ ≠ 0 := by
      by_contra hc
      push_neg at hc
      have hb : (algF Bs.ψ θ true A B).map p = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨Φ, hΦ, rfl⟩
        exact (Submodule.mem_bot ℂ).2 (hc Φ hΦ)
      rw [hm.mapA.onto] at hb
      exact top_ne_bot hb
    obtain ⟨Φ, hΦ, hp⟩ := this
    obtain ⟨ΦD, hΦD, hd⟩ := hO.algA Φ hΦ
    have hK' : ΦD ∈ K := hK ▸ hΦD
    exact hp (by rw [hdat _ _ hd]; exact hK'.2)
  ·
    intro N hN hKN
    have hNS : ∀ ΦD ∈ N, ΦD ∈ algD Γ.M Bs.ψ Bs.emb := fun ΦD h => hN.1.1 h
    let NI : Submodule ℂ Pi :=
      { carrier := {y | ∃ ΦD ∈ N, p (dF ΦD) = y}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, by rw [dF_add a (hS _ (hNS _ ha)) b (hS _ (hNS _ hb)), map_add]⟩
        zero_mem' := ⟨0, zero_mem _, by rw [dF_zero, map_zero]⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          exact ⟨c • a, Submodule.smul_mem _ c ha, by rw [dF_smul c a (hS _ (hNS _ ha)), map_smul]⟩ }
    have hirr := hm.irred.2 NI ?_ ?_
    · rcases hirr with hb | ht
      · left
        refine le_antisymm (fun ΦD hΦD => ⟨hNS _ hΦD, ?_⟩) hKN
        have : p (dF ΦD) ∈ NI := ⟨ΦD, hΦD, rfl⟩
        rw [hb] at this
        exact (Submodule.mem_bot ℂ).1 this
      · right
        refine le_antisymm (fun ΦD h => hNS _ h) (fun ΦD hΦD => ?_)
        have : p (dF ΦD) ∈ NI := by rw [ht]; trivial
        obtain ⟨ΨD, hΨ, he⟩ := this
        have hd : ΦD - ΨD ∈ K := ⟨sub_mem hΦD (hNS _ hΨ), by
          rw [dF_sub _ (hS _ hΦD) _ (hS _ (hNS _ hΨ)), map_sub, he, sub_self]⟩
        have := add_mem (hKN hd) hΨ
        rwa [sub_add_cancel] at this
    · rintro g hg _ ⟨ΦD, hΦD, rfl⟩
      refine ⟨_, _root_.GlobalTheory.T.finite_adelic_stabilizer_fixes_kappa hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ Xc om om' cA cB hθ hTr hO hT
        Pi rf rl p p' hm N hN.1 g hg ΦD hΦD, ?_⟩
      rw [(hWf g hg ΦD (hNS _ hΦD)).2, hm.mapA.eqf g hg _ (hAlgF _ (hNS _ hΦD))]
    · rintro τ Y hY _ ⟨ΦD, hΦD, rfl⟩
      obtain ⟨Φ₁D, hΦ₁D, Φ₁, hΦ₁, hd, hder⟩ := _root_.GlobalTheory.T.weil_lie_algebra_action_by_line_derivatives hP D Bs.ψ θ W W₁ X A A₁ B α β ν 𝓕 ν₁ 𝓕₁ ωA ωB e Bs Γ
        Xc om om' cA cB hθ hTr hO hT Pi rf rl p p' hm N hN.1 τ Y hY ΦD hΦD (dF ΦD) (hdat' _ (hS _ (hNS _ hΦD)))
      refine ⟨Φ₁D, hΦ₁D, ?_⟩
      rw [← hdat _ _ hd]
      exact hm.mapA.eql τ Y hY _ (hAlgF _ (hNS _ hΦD)) _ hΦ₁ hder
  ·
    intro Φ _ ΦD hΦD hd
    rw [hdat _ _ hd]
    exact ⟨fun h => h.2, fun h => ⟨hΦD, h⟩⟩
end GlobalTheory.SquareAgree
