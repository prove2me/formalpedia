-- Prove2me | solution 1 for GlobalTheory.GalTheta.exists_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:15:58.676877+00:00
-- url     : https://prove2.me/submissions/2252f876-b74a-4b2c-8845-98df2e6a9415

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountableStatement
import Definitions.hex_36.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructureStatement
import Definitions.hex_98.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumnsStatement
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignedTranslationAddSelfDualLatticeStatement
import Definitions.hex_c2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverageStatement
import Definitions.hex_9d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFourStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNsmulPaddedLatticeMemBasisProductStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdaptedTorsionLiftDeeperLevelStatement
import Definitions.hex_34.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdaptedPointChangeOfRationalBasisStatement
import Definitions.hex_d2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCombPeriodicTwiceLevelStatement
import Definitions.hex_6c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariantStatement
import Definitions.hex_27.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateGaloisRationalityCmPoints
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_GalTheta_weilElement_smul_mem_thetaLattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_8d.Thm_GlobalTheory_GalTheta_IsTr_pad
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_d8.hex_4b.Thm_GlobalTheory_GalTheta_U_pad
import Theorems.hex_4a.hex_13.Thm_GlobalTheory_GalTheta_U_zero
import Theorems.hex_96.hex_a0.Thm_GlobalTheory_GalTheta_differentiable_U
import Theorems.hex_90.hex_5f.Thm_GlobalTheory_GalTheta_differentiable_pad
import Theorems.hex_ee.hex_64.Thm_GlobalTheory_GalTheta_pad_nsmul
import Theorems.hex_0d.hex_27.Thm_GlobalTheory_GalTheta_pad_zero
import Theorems.hex_8c.hex_22.Thm_GlobalTheory_T_U_pullB_ne_zero_and_invariant_four_smul
import Theorems.hex_96.hex_77.Thm_GlobalTheory_T_exists_nonzero_theta_of_finite_level_average
import Theorems.hex_b5.hex_cd.Thm_GlobalTheory_T_exists_nsmul_padded_lattice_mem_basis_product
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_T_inducedType_thetaGenusOne_permutes
import Theorems.hex_30.hex_b3.Thm_GlobalTheory_T_signedTranslation_add_selfDual_lattice
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_T_theta_space_selfDual_pair_at_most_line
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.GalTheta
namespace GlobalTheory.GalTheta
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ) {N N' m r : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : SD D L) (hL' : SD D L') (b : Fin r → Matrix (Fin N') (Fin (N + m)) D.host.E) (hb : OnB D b)
    (e₀ G : VC D N N' → ℂ) (he : e₀ ∈ Th D (tor0 D cc δ) L L')
    (hGe : IsTr D (tor0 D cc δ) (La D (tor0 D cc δ) L L') e₀ G) :
    ∃ G₁, IsTr D (tor0 D cc δ) (LaB D (tor0 D cc δ) b) (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ))) G₁ ∧
      G = fun z => G₁ (pad D m z) := by
  have hG : admG1 D := (GlobalTheory.T.inducedType_thetaGenusOne_permutes D).1
  obtain ⟨hline, -, hint, hdual, hfg, -, hq⟩ :=
    GlobalTheory.T.theta_space_selfDual_pair_at_most_line D hG cc δ hc N N' (La D (tor0 D cc δ) L L') (Or.inr ⟨L, L', hL, hL', rfl⟩)
  obtain ⟨hS, t, ht2, ht0, ht4⟩ := GlobalTheory.T.U_pullB_ne_zero_and_invariant_four_smul D hG cc δ hc (N + m) N' r b hb
  obtain ⟨R, hR, hRA⟩ := GlobalTheory.T.exists_nsmul_padded_lattice_mem_basis_product D hG cc δ hc N N' m r L L' b hb hfg
  set S := pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ)) with hSdef
  have hF0 : (fun z : VC D N N' => U D (tor0 D cc δ) t S (pad D m z)) ≠ 0 := by
    intro h
    have := congrFun h 0
    rw [pad_zero] at this
    exact ht0 this
  obtain ⟨P, hPt, hP, hP0⟩ := GlobalTheory.T.exists_nonzero_theta_of_finite_level_average D (tor0 D cc δ) N N' _ hfg hint hdual hq
    (GlobalTheory.T.signedTranslation_add_selfDual_lattice D _ N N' _ hint hq (weilElement_smul_mem_thetaLattice D hG cc δ L L'))
    (fun z : VC D N N' => U D (tor0 D cc δ) t S (pad D m z))
    ((differentiable_U D _ t hS).comp (differentiable_pad D m)) hF0 (4 * R) (by omega) (by
      intro x hx
      rw [U_pad, pad_nsmul, mul_smul, ht4 _ (hRA x hx)])
  obtain ⟨a, ha⟩ := hline e₀ he P hP hP0
  have h1 : IsTr D (tor0 D cc δ) (La D (tor0 D cc δ) L L') P e₀ := by
    have := IsTr.single D (tor0 D cc δ) (A := La D (tor0 D cc δ) L L') P a 0 1 one_pos (by simp)
    rw [U_zero] at this
    rw [ha]; exact this
  obtain ⟨G₁, hG₁, hGG⟩ := IsTr.pad D _ hR hRA ((hPt.trans D _ h1).trans D _ hGe)
  refine ⟨G₁, IsTr.trans D _ ?_ hG₁, hGG⟩
  have := IsTr.single D (tor0 D cc δ) (A := LaB D (tor0 D cc δ) b) S 1 t 2 two_pos ht2
  simpa using this
end GlobalTheory.GalTheta
