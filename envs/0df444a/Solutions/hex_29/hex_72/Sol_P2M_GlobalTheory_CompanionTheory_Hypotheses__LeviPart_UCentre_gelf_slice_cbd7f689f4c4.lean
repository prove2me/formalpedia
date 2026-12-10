-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCentre_gelf_slice_cbd7f689f4c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T12:19:54.859557+00:00
-- url     : https://prove2.me/submissions/06a0111c-1d85-4077-821a-79936481460c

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
import Theorems.hex_36.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCentre_word_slice_9886c369cb58
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
    {s : GA D V' →* GA D V} (hs : ∀ h, EmbRel V V' ι (s h) h) (τ : D.what₂.Tau) {y : GA D V} (hy : ∀ h, s h * y = y * s h)
    (k : ℕ) (G : GlobalTheory.Mem.AutSpace.SmFun θ V) :
    gelf θ V' τ k (fun h => G.1 (s h * y)) = fun h =>
      (GlobalTheory.SmoothForms.gelfA (fun p q : Fin V'.rank => GlobalTheory.Mem.RealTranslate.derEnd hθ τ ((frameMat V V' ι).map (tauE D τ) *
        Matrix.single p q (1 : ℂ) * ((gramAt D V' τ)⁻¹ * ((frameMat V V' ι).map (tauE D τ))ᴴ * gramAt D V τ))) k G).1 (s h * y) := by
  funext h
  rw [gelf, GlobalTheory.SmoothForms.gelfA, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have e := word_slice hθ hι hs τ hy (List.ofFn fun a : Fin (k + 1) => Matrix.single (idx a) (idx (a + 1)) (1 : ℂ)) G
  rw [List.map_ofFn, List.map_ofFn] at e
  exact congrFun e h
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCentre
