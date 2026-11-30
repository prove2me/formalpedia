-- Prove2me | solution 1 for GlobalTheory.FockCompare.isFockCx_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:04.685706+00:00
-- url     : https://prove2.me/submissions/c0083df1-b7af-4d8e-99cc-44acbd87bd99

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
import Theorems.hex_61.hex_e3.Thm_GlobalTheory_FockCompare_Chart_wAt_iota
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_32.hex_63.Thm_GlobalTheory_FockCompare_isKinf_iff
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_FockCompare_eq_neg_of_commute
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_FockCompare_jR_jR
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_69.hex_67.Thm_GlobalTheory_FockCompare_Chart_iota_pi
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_FockCompare_Chart_real_ext
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
import Theorems.hex_17.hex_48.Thm_GlobalTheory_FockCompare_SymplVal_valTau_sympl
import Theorems.hex_d9.hex_87.Thm_GlobalTheory_FockCompare_jR_apply
import Theorems.hex_e8.hex_64.Thm_GlobalTheory_FockCompare_piW_apply
import Theorems.hex_15.hex_74.Thm_GlobalTheory_T_adelicUnitary_action_at_real_place
import Theorems.hex_81.hex_93.Thm_GlobalTheory_T_complexStructureOfInvolutions_properties
import Theorems.hex_39.hex_9c.Thm_GlobalTheory_T_exists_real_point_unitary_with_components
import Theorems.hex_32.hex_e7.Thm_GlobalTheory_T_neg_traceSymplecticForm_complexStructure_pos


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
    (hA : ∀ τ, Rel V τ (A τ) (s τ)) (hB : ∀ τ, Rel W τ (B τ) (s' τ)) {J : WA V W →+ WA V W}
    (hJ : IsFockCx θ V W A B J) :
    (∀ x, IsRealW V W x → piW θ V W (J x) = jR V W s s' (piW θ V W x)) ∨
      ∀ x, IsRealW V W x → piW θ V W (J x) = (-jR V W s s') (piW θ V W x) := by
  have hs := fun τ => ((hA τ).cart hV).1
  have hs' := fun τ => ((hB τ).cart hW).1
  choose g hg g' hg' hgj using fun τ => (GlobalTheory.T.complexStructureOfInvolutions_properties D V W τ _ _ (hs τ) (hs' τ)).2.2.2
  obtain ⟨k, hk, hkg⟩ := GlobalTheory.T.exists_real_point_unitary_with_components D θ σ h V g fun τ => (hg τ).1
  obtain ⟨k', hk', hkg'⟩ := GlobalTheory.T.exists_real_point_unitary_with_components D θ σ h W g' fun τ => (hg' τ).1
  have hK : IsKinf θ V A k := (isKinf_iff hV hA k).2 ⟨hk, fun τ => by rw [hkg]; exact (hg τ).2⟩
  have hK' : IsKinf θ W B k' := (isKinf_iff hW hB k').2 ⟨hk', fun τ => by rw [hkg']; exact (hg' τ).2⟩
  have hact := (GlobalTheory.T.adelicUnitary_action_at_real_place D θ h.inf).2 V W k k'
  have hT : ∀ x, piW θ V W (actHom V W k k' x) = jR V W s s' (piW θ V W x) := fun x => funext fun τ => by
    rw [piW_apply, (hact x).1, hkg, hkg']
    exact (hgj τ _).symm
  let J' : RW V W →+ RW V W := (piW θ V W).comp (J.comp (iotaW σ V W))
  have hJ' : ∀ z, J' z = piW θ V W (J (iotaW σ V W z)) := fun _ => rfl
  have h1 : ∀ z, J' (J' z) = -z := fun z => by
    rw [hJ', hJ', h.iota_pi (hJ.real _ (h.real_iota V W z)), hJ.sq _ (h.real_iota V W z), map_neg, h.pi_iota]
  have h2 : ∀ z, J' (jR V W s s' z) = jR V W s s' (J' z) := fun z => by
    have e : iotaW σ V W (jR V W s s' z) = actHom V W k k' (iotaW σ V W z) :=
      h.real_ext (h.real_iota V W _) ((hact _).2 (h.real_iota V W z)) (by rw [hT, h.pi_iota, h.pi_iota])
    rw [hJ', hJ', e, hJ.kcomm k k' hK hK' _ (h.real_iota V W z), hT]
  have h3 : ∀ z τ, valTau θ τ (sympl V W (J (iotaW σ V W z)) (iotaW σ V W z)) = symplC V W τ (J' z τ) (z τ) :=
    fun z τ => by rw [valTau_sympl h.inf, h.wAt_iota]; rfl
  have h4 : ∀ y : RW V W, (∀ τ, 0 ≤ symplC V W τ (jR V W s s' y τ) (y τ)) → y = 0 := fun y hy => funext fun τ => by
    by_contra hne
    have := GlobalTheory.T.neg_traceSymplecticForm_complexStructure_pos D V W τ _ _ (hs τ) (hs' τ) (y τ) hne
    have h5 := hy τ
    rw [jR_apply] at h5
    linarith
  obtain ⟨ε, hε | hε, hd⟩ := hJ.defin
  · refine Or.inr fun x hx => ?_
    have := eq_neg_of_commute J' (jR V W s s').toAddMonoidHom h1 (jR_jR hs hs') h2 (fun y hy => h4 y fun τ => by
      have h5 := (hd _ (h.real_iota V W y)).1 τ
      rw [hε, one_mul, h3, hy] at h5
      exact h5) (piW θ V W x)
    rw [hJ', h.iota_pi hx] at this
    exact this
  · refine Or.inl fun x hx => ?_
    have := eq_neg_of_commute J' (-jR V W s s').toAddMonoidHom h1 (fun z => by
        show -jR V W s s' (-jR V W s s' z) = -z
        rw [map_neg, neg_neg, jR_jR hs hs']) (fun z => by
        show J' (-jR V W s s' z) = -jR V W s s' (J' z)
        rw [map_neg, h2]) (fun y hy => h4 y fun τ => by
      have h5 := (hd _ (h.real_iota V W y)).1 τ
      have h6 : J' y τ = (-1 : ℝ) • jR V W s s' y τ := by rw [hy, neg_one_smul]; rfl
      have h7 := symplC_smul_left V W τ (-1) (jR V W s s' y τ) (y τ)
      rw [hε, h3, h6] at h5
      have h8 := h5.trans_eq (congrArg (fun r : ℝ => -1 * r) h7)
      linarith) (piW θ V W x)
    rw [hJ', h.iota_pi hx] at this
    rw [this]
    exact neg_neg _
end GlobalTheory.FockCompare
