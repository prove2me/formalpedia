-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCentre_s_oneP_958a369c56b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:49:26.783832+00:00
-- url     : https://prove2.me/submissions/bb036c40-9c9b-49b1-8e21-50ab4712f4ea

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_87.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanIwasawaMinimalParabolic
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_40.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QminorPolyMap
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetAddOneSubEqSumQminorStatement
import Definitions.hex_9d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TracedQminorComatrixTruncatedInverseStatement
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonicStatement
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Definitions.hex_f9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdeal
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_69.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FrameMatEqGlobal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_a5.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfRationalFrames
import Definitions.hex_da.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbedding
import Definitions.hex_b5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterActionTransportChart
import Definitions.hex_3b.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbeddingStatement
import Definitions.hex_0b.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockBasisChangeEntriesStatement
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedFrameOrthogonalSubspaceStatement
import Definitions.hex_55.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterLocalNontrivialStatement
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreservedStatement
import Definitions.hex_8b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GelfandEigenvalueCasimirScalarStatement
import Definitions.hex_96.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AutomorphicFunctionRestrictBlockStatement
import Definitions.hex_ab.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntriesStatement
import Definitions.hex_9d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntriesStatement
import Definitions.hex_88.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtensionStatement
import Definitions.hex_2a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicFiniteType
import Theorems.hex_3f.hex_6a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCentre_frame_isom_a5fd6a3ac619
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_04.hex_6b.Thm_Formalism_FourierDecayAlt_Q_EabLie_exp_mem_UH
import Theorems.hex_7a.hex_5a.Thm_Formalism_FourierDecayAlt_Q_TInvW_exp_mem_UH
import Theorems.hex_11.hex_99.Thm_Formalism_FourierDecayAlt_Q_TPresLie_exp_mem_UH
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_47.hex_b7.Thm_Formalism_L2_Fam_ThC_gramAt_herm
import Theorems.hex_3f.hex_4c.Thm_Formalism_L2_Fam_ThC_gramAt_unit
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a7.hex_fc.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_exp_mem_UH
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4c.hex_53.Thm_GlobalTheory_EmbAtPlace_embRel_atTau
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_Mem_UnitaryEmb_exists_embHom
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_72.hex_89.Thm_GlobalTheory_SmVec_exp_mem_UH
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_SmoothAutCheck_gramAt_herm
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_64.hex_a9.Thm_GlobalTheory_SmoothForms_exp_mem_UH
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_T_hermitian_form_change_of_basis_lie
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ee.hex_40.Thm_QmCapCommW_exp_mem_UH
import Theorems.hex_98.hex_e1.Thm_QnRdSkewW_exp_mem_UH
import Theorems.hex_41.hex_5d.Thm_QnYLeibnizW_exp_mem_UH
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCentre
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCentre
theorem _root_.solution (hθ : IsInfFam θ) {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V} (hι : HSpace.IsIsomEmb V' V ι)
    {s : GA D V' →* GA D V} (hs : ∀ h, EmbRel V V' ι (s h) h) {τ : D.what₂.Tau}
    {A : Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (hA : A ∈ lieAt V' τ) (t : ℝ) :
    s (oneP θ V' τ A t) = oneP θ V τ ((frameMat V V' ι).map (tauE D τ) * A *
      ((gramAt D V' τ)⁻¹ * ((frameMat V V' ι).map (tauE D τ))ᴴ * gramAt D V τ)) t := by
  obtain ⟨-, -, f3, f4, f5⟩ := GlobalTheory.T.hermitian_form_change_of_basis_lie (gramAt D V τ) (gramAt D V' τ) ((frameMat V V' ι).map (tauE D τ)) (GlobalTheory.SmoothForms.RealPts.gramAt_herm V τ) (GlobalTheory.SmoothForms.RealPts.gramAt_herm V' τ) (GlobalTheory.SmoothForms.RealPts.gramAt_unit V τ) (GlobalTheory.SmoothForms.RealPts.gramAt_unit V' τ) (frame_isom hι τ)
  have R := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V
  have R' := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V'
  obtain ⟨s₀, -, hs₀, -⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D V V' ι hι
  have hg := GlobalTheory.SmoothAutCheck.exp_mem_UH (R.1 τ).2 (X := (frameMat V V' ι).map (tauE D τ) * A *
      ((gramAt D V' τ)⁻¹ * ((frameMat V V' ι).map (tauE D τ))ᴴ * gramAt D V τ)) (f3 A hA) t
  have hh := GlobalTheory.SmoothAutCheck.exp_mem_UH (R'.1 τ).2 hA t
  have e := GlobalTheory.EmbAtPlace.embRel_atTau D θ hθ V' V ι τ _ _ hh hg ⟨f4 A t, f5 A t⟩
  rw [hs₀] at e
  have e' := (hs₀ _ _).1 (hs (oneP θ V' τ A t))
  exact e'.trans e.symm
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCentre
