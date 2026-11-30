-- Prove2me | solution 1 for GlobalTheory.FockCompare.ofSign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:44:14.391596+00:00
-- url     : https://prove2.me/submissions/f50c3fe5-ddae-445f-89c0-604e9df53d1a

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
import Theorems.hex_43.hex_71.Thm_GlobalTheory_FockCompare_kfin_iff
import Theorems.hex_bd.hex_2b.Thm_GlobalTheory_FockCompare_rel_of_monomial
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_78.hex_fa.Thm_GlobalTheory_T_exists_signature_decomposition_diagonal
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_T_frame_basis_matrix_orthogonal_properties
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_T_sign_involution_diagonal_iff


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
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.FockCompare
theorem _root_.solution {Wl : WeilTied D X T} (b : ∀ V : HSp D, Module.Basis (Fin V.rank) D.host.E V.V)
    (s : ∀ V : HSp D, InvFam V) (h : ∀ V : HSp D, V.SigOK → Adapted V (b V) (s V) ∧ IsSignFam V (s V))
    (ht : TieOn Wl s) : ∃ K : Formalism.L2.Theta.KfinTied Wl, Matches K b s := by
  have hA : ∀ (V : HSp D) (τ : D.what₂.Tau),
      ∃ A : Matrix (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) (Fin V.rank) ℂ, V.SigOK →
        Rel V τ A (s V τ) ∧ ∀ a i j, (A * (V.frame.toMatrix (b V)).map (tauE D τ)) a i ≠ 0 →
          (A * (V.frame.toMatrix (b V)).map (tauE D τ)) a j ≠ 0 → i = j := fun V τ => by
    by_cases hV : V.SigOK
    · obtain ⟨⟨ho, hpm⟩, hsf⟩ := h V hV
      obtain ⟨hu, -, h3⟩ := (GlobalTheory.T.frame_basis_matrix_orthogonal_properties D V).2 (b V)
      obtain ⟨hd, hdiag, -⟩ := h3 ho τ
      obtain ⟨A, h1, h2⟩ := GlobalTheory.T.exists_signature_decomposition_diagonal _ _ _ (gramAt D V τ) _ _ (hV (tauE D τ)) (by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (hu.map _).ne_zero) hd hdiag
      exact ⟨A, fun _ => ⟨rel_of_monomial hV τ (b V) ho
        ((GlobalTheory.T.sign_involution_diagonal_iff D V (b V) ho τ (s V τ)).1 ⟨hsf τ, hpm τ⟩) h1 h2, h2⟩⟩
    · exact ⟨0, fun h => absurd h hV⟩
  choose A hA using hA
  exact ⟨{ cpt := A
           cpt_gram := fun V hV τ => (hA V τ hV).1.1
           bas := fun V => V.frame.toMatrix (b V)
           bas_unit := fun V _ => ((GlobalTheory.T.frame_basis_matrix_orthogonal_properties D V).2 (b V)).1
           bas_orth := fun V hV i j hij => by
            rw [((GlobalTheory.T.frame_basis_matrix_orthogonal_properties D V).2 (b V)).2.1 i j]; exact (h V hV).1.1 i j hij
           cpt_bas := fun V hV τ => (hA V τ hV).2
           kfin := (kfin_iff Wl A s fun V hV τ => (hA V τ hV).1).2 ht },
    fun V hV => ⟨rfl, (h V hV).1, (h V hV).2, fun τ => (hA V τ hV).1⟩⟩
end GlobalTheory.FockCompare
