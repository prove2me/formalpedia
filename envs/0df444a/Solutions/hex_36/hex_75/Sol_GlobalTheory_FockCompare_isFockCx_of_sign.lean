-- Prove2me | solution 1 for GlobalTheory.FockCompare.isFockCx_of_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:39:59.979393+00:00
-- url     : https://prove2.me/submissions/a240cca3-8519-4de2-8d6e-82e6af24904d

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_37.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijectiveStatement
import Definitions.hex_06.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmTypeStatement
import Definitions.hex_45.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChartStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmoothStatement
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CanonicalCommutationRelationsWeylNumberStatement
import Definitions.hex_9d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreationStatement
import Definitions.hex_79.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApplyStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompatStatement
import Definitions.hex_e2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanishStatement
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormulaStatement
import Definitions.hex_95.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlaceStatement
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponentsStatement
import Definitions.hex_09.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermitianMajorantIsCartanInvolutionAndCommuteIffStatement
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePosStatement
import Definitions.hex_13.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComplexStructureOfInvolutionsPropertiesStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctionsStatement
import Definitions.hex_5c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLinesStatement
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmoothStatement
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeQuasiInvariantAndLevelStatement
import Definitions.hex_5e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroupStatement
import Definitions.hex_37.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTopStatement
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BddAboveOfSpanningPeriodsStatement
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormThetaFunctionPeriodicRealVariablesStatement
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIffStatement
import Definitions.hex_77.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalPropertiesStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JpqMulMonomialEqMulSignDiagonalStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonalStatement
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonalStatement
import Definitions.hex_a2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHeisenbergDerivativeLinearOperatorsStatement
import Definitions.hex_43.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelationStatement
import Definitions.hex_1a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqZeroOfCreationEqZeroStatement
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Theorems.hex_85.hex_2f.Thm_GlobalTheory_FockCompare_valTau_sympl
import Theorems.hex_34.hex_a7.Thm_GlobalTheory_FockCompare_valTau_sub
import Theorems.hex_25.hex_ae.Thm_GlobalTheory_FockCompare_isRealW_neg
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_32.hex_63.Thm_GlobalTheory_FockCompare_isKinf_iff
import Theorems.hex_aa.hex_99.Thm_GlobalTheory_FockCompare_symplC_jAt_le
import Theorems.hex_46.hex_49.Thm_GlobalTheory_FockCompare_actC_smul
import Theorems.hex_69.hex_67.Thm_GlobalTheory_FockCompare_Chart_iota_pi
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_FockCompare_Chart_real_ext
import Theorems.hex_17.hex_48.Thm_GlobalTheory_FockCompare_SymplVal_valTau_sympl
import Theorems.hex_e8.hex_64.Thm_GlobalTheory_FockCompare_piW_apply
import Theorems.hex_30.hex_99.Thm_GlobalTheory_FockCxAlg_actC_smul
import Theorems.hex_15.hex_74.Thm_GlobalTheory_T_adelicUnitary_action_at_real_place
import Theorems.hex_81.hex_93.Thm_GlobalTheory_T_complexStructureOfInvolutions_properties
import Theorems.hex_32.hex_e7.Thm_GlobalTheory_T_neg_traceSymplecticForm_complexStructure_pos
import Theorems.hex_29.hex_1a.Thm_GlobalTheory_T_realAdele_ext_and_standardCharacter_formula
import Theorems.hex_11.hex_db.Thm_GlobalTheory_T_symplectic_real_part_vanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.FockCompare
theorem _root_.solution (h : Chart θ σ) {V W : HSp D} (hV : V.SigOK) (hW : W.SigOK) {A B} {s : InvFam V} {s' : InvFam W}
    (hA : ∀ τ, Rel V τ (A τ) (s τ)) (hB : ∀ τ, Rel W τ (B τ) (s' τ)) {J : WA V W →+ WA V W} (hc : Continuous J)
    (hr : ∀ x, IsRealW V W x → IsRealW V W (J x)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hJ : ∀ x, IsRealW V W x → ∀ τ, wAt θ V W τ (J x) = ε • jAt V W τ (s τ) (s' τ) (wAt θ V W τ x)) :
    IsFockCx θ V W A B J := by
  have hs := fun τ => ((hA τ).cart hV).1
  have hs' := fun τ => ((hB τ).cart hW).1
  have hal := fun τ => GlobalTheory.T.complexStructureOfInvolutions_properties D V W τ _ _ (hs τ) (hs' τ)
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  refine ⟨hc, hr, fun x hx => ?_, fun x y hx hy => ?_, fun k k' hk hk' x hx => ?_, -ε, ?_, fun x hx => ⟨fun τ => ?_, fun h0 => ?_⟩⟩
  · refine h.real_ext (hr _ (hr _ hx)) (isRealW_neg hx) (funext fun τ => ?_)
    rw [map_neg, piW_apply, hJ _ (hr _ hx), hJ _ hx, jAt_smul, smul_smul, hεε, one_smul, (hal τ).1]
    rfl
  · rw [← sub_eq_zero]
    refine (GlobalTheory.T.realAdele_ext_and_standardCharacter_formula D θ σ h _ ?_).1 fun τ => ?_
    · rw [map_sub, (GlobalTheory.T.symplectic_real_part_vanish D V W _ _).1 (Or.inl (hr _ hx)), (GlobalTheory.T.symplectic_real_part_vanish D V W _ _).1 (Or.inl hx), sub_zero]
    · rw [valTau_sub, valTau_sympl h.inf, valTau_sympl h.inf, hJ _ hx, hJ _ hy, symplC_smul_left, symplC_smul_right,
        ← mul_assoc, hεε, one_mul, (hal τ).2.1, sub_self]
  · have hact := (GlobalTheory.T.adelicUnitary_action_at_real_place D θ h.inf).2 V W k k'
    refine h.real_ext (hr _ ((hact x).2 hx)) ((hact _).2 (hr _ hx)) (funext fun τ => ?_)
    rw [piW_apply, piW_apply, hJ _ ((hact x).2 hx), (hact _).1, (hact _).1, hJ _ hx,
      (hal τ).2.2.1 _ _ (((isKinf_iff hV hA k).1 hk).2 τ) (((isKinf_iff hW hB k').1 hk').2 τ)]
    exact (actC_smul V W _ _ ε _).symm
  · rcases hε with h | h <;> rw [h] <;> norm_num
  · rw [valTau_sympl h.inf, hJ _ hx, symplC_smul_left, ← mul_assoc, neg_mul, hεε]
    have := symplC_jAt_le hs hs' τ (wAt θ V W τ x)
    linarith
  · rw [← h.iota_pi hx, ← (iotaW σ V W).map_zero]
    congr 1
    funext τ
    by_contra hne
    have h1 := GlobalTheory.T.neg_traceSymplecticForm_complexStructure_pos D V W τ _ _ (hs τ) (hs' τ) (wAt θ V W τ x) hne
    have h2 := h0 τ
    rw [valTau_sympl h.inf, hJ _ hx, symplC_smul_left] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [h3] at hεε; norm_num at hεε
    · rw [h3] at h1; norm_num at h1
end GlobalTheory.FockCompare
