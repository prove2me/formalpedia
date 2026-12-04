-- Prove2me | Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:49:18.220667+00:00
-- url     : https://prove2.me/theorems/6d4a4b98-1ecd-5d1a-ad00-1b7e7d73fd6b
-- title:
--   Hermitian Code Word Weil Element Mem Quadratic Field
-- statement:
--   Definitions and structural lemmas for Hermitian Code Word Weil Element Mem Quadratic Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HermitianCodeWordWeilElementMemQuadraticField.lean

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_69.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorNormLeIffTensorNormBound
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatio
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumNormConjCmPointsAllEmbeddings
import Definitions.hex_ad.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureEmbeddingExtendingOnAlgebraic
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorPlaceNorm_fockF_eq_fockS
import Theorems.hex_29.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorPlaceNorm_fockS_self_nonneg
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e6.hex_34.Thm_GlobalTheory_JetConj_JetRel_of_pow
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_Mem_FieldsLaws_mem_Kq_iff
import Theorems.hex_b6.hex_50.Thm_GlobalTheory_Mem_Pre_T_cond
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_5f.hex_30.Thm_GlobalTheory_TensorNormCompare_exists_fock_bound
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_TensorNormCompare_extremal_fock_pos
import Theorems.hex_59.hex_cf.Thm_GlobalTheory_TensorNormCompare_finiteDimensional_nablaSq
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_75.hex_fa.Thm_GlobalTheory_ThetaConj_cj_of_mem
import Theorems.hex_f2.hex_2e.Thm_GlobalTheory_ThetaConj_exists_cj_Qbar_eq
import Theorems.hex_6c.hex_ff.Thm_GlobalTheory_TrueChars_absNorm_span_of_mul_eq
import Theorems.hex_25.hex_e2.Thm_GlobalTheory_TrueChars_exists_nat_red
import Theorems.hex_72.hex_6d.Thm_GlobalTheory_TrueChars_liftHom_spec
import Theorems.hex_81.hex_7d.Thm_GlobalTheory_TrueChars_roots_of_isPrimitiveRoot
import Theorems.hex_20.hex_cf.Thm_GlobalTheory_exists_comap_eq_or_eq_conj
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
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Psi
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
def resCh : ℕ := ringChar (Res P)
instance resCh_prime : Fact (resCh P).Prime :=
  haveI : Finite (Res P) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  ⟨CharP.prime_ringChar (Res P)⟩
instance resCh_charP : CharP (Res P) (resCh P) := ringChar.charP _
@[reducible] def resAlg : Algebra (ZMod (resCh P)) (Res P) := ZMod.algebra _ _
def psiRes : AddChar (Res P) ℂ :=
  letI := resAlg P
  (ZMod.stdAddChar (N := resCh P)).compAddMonoidHom (Algebra.trace (ZMod (resCh P)) (Res P)).toAddMonoidHom
def psiWeil (ξ : E) : AddChar (Res P) ℂ := (psiRes P).mulShift (redP P ξ)
variable {P}
theorem resCh_eq {T : ℕ} (hT : T.Prime) (h : Ideal.absNorm P.asIdeal = T) : resCh P = T := by
  have h1 : ((T : ℕ) : Res P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), Ideal.Quotient.eq_zero_iff_mem, ← h]
    exact Ideal.absNorm_mem _
  exact (Nat.prime_dvd_prime_iff_eq (resCh_prime P).out hT).1 ((CharP.cast_eq_zero_iff (Res P) _ _).1 h1)
theorem card_res (P : HeightOneSpectrum (𝓞 E)) : Nat.card (Res P) = Ideal.absNorm P.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem psiRes_intCast {T : ℕ} (hT : T.Prime) (h : Ideal.absNorm P.asIdeal = T) (b : ℤ) :
    psiRes P (b : Res P) = Complex.exp (2 * Real.pi * Complex.I * b / (T : ℂ)) := by
  letI := resAlg P
  haveI : Finite (Res P) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  have h1 : Module.finrank (ZMod (resCh P)) (Res P) = 1 := by
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod (resCh P)) (V := Res P)
    rw [card_res, h, Nat.card_zmod, ← resCh_eq hT h] at h2
    exact Nat.pow_right_injective (resCh_prime P).out.two_le (by simpa using h2.symm)
  have h3 : Algebra.trace (ZMod (resCh P)) (Res P) (b : Res P) = (b : ZMod (resCh P)) := by
    rw [← map_intCast (algebraMap (ZMod (resCh P)) (Res P)), Algebra.trace_algebraMap, h1, one_smul]
  show ZMod.stdAddChar (Algebra.trace (ZMod (resCh P)) (Res P) (b : Res P)) = _
  rw [h3, ZMod.stdAddChar_coe, resCh_eq hT h]
theorem exists_intCast_res {T : ℕ} (hT : T.Prime) (h : Ideal.absNorm P.asIdeal = T) (c : Res P) : ∃ b : ℤ, (b : Res P) = c := by
  letI := resAlg P
  haveI : Finite (Res P) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  have hb : Function.Bijective (algebraMap (ZMod (resCh P)) (Res P)) :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨(algebraMap (ZMod (resCh P)) (Res P)).injective, by
      rw [card_res, h, Nat.card_zmod, resCh_eq hT h]⟩
  obtain ⟨z, rfl⟩ := hb.2 c
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨b, (map_intCast _ b).symm⟩
theorem psiWeil_apply {T : ℕ} (hT : T.Prime) (h : Ideal.absNorm P.asIdeal = T) (ξ : E) (c : Res P) (b : ℤ)
    (hb : redP P ξ * c = (b : Res P)) : psiWeil P ξ c = Complex.exp (2 * Real.pi * Complex.I * b / (T : ℂ)) := by
  rw [psiWeil, AddChar.mulShift_apply, hb, psiRes_intCast hT h]
theorem psiRes_ne_one (P : HeightOneSpectrum (𝓞 E)) : psiRes P ≠ 1 := by
  letI := resAlg P
  haveI : Finite (Res P) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod (resCh P)) (Res P) 1
  intro e
  have h1 : ZMod.stdAddChar (Algebra.trace (ZMod (resCh P)) (Res P) x) = 1 := DFunLike.congr_fun e x
  rw [hx, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := resCh P))] at h1
  exact one_ne_zero (ZMod.injective_stdAddChar h1)
theorem psiWeil_ne_one {ξ : E} (h : redP P ξ ≠ 0) : psiWeil P ξ ≠ 1 := fun e =>
  psiRes_ne_one P (AddChar.ext _ _ fun x => by
    have h1 : psiRes P (redP P ξ * ((redP P ξ)⁻¹ * x)) = 1 := DFunLike.congr_fun e ((redP P ξ)⁻¹ * x)
    rwa [mul_inv_cancel_left₀ h] at h1)
theorem psiWeil_pow (ξ : E) (c : Res P) : psiWeil P ξ c ^ resCh P = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
end Psi
section Seen
variable {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word)
open Classical in

def tauAt (w : HeightOneSpectrum (𝓞 X.K)) : Pr.vT u ≃ X.Tau :=
  if h : ∃ e : Pr.vT u ≃ X.Tau, ∀ P, SeesP w (e P) P.1 ∨ SeesPbar w (e P) P.1 then h.choose
  else Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPr.vT_card u]; rfl)
include hPr in

theorem eq_of_sees {w : HeightOneSpectrum (𝓞 X.K)} {τ : X.Tau} {P P' : Pr.vT u} (h : SeesP w τ P.1 ∨ SeesPbar w τ P.1)
    (h' : SeesP w τ P'.1 ∨ SeesPbar w τ P'.1) : P = P' := by
  have key : ∀ A B : Pr.vT u, A.1 ≠ conjPrime₂ B.1 := fun A B e =>
    conj_piT_notMem hPr u B (by
      have := decoFin_mem_of_mem_divs A.2
      rw [e, mem_conjP] at this
      exact this)
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Subtype.ext (h.symm.trans h')
  · exact absurd (h.symm.trans h') (key _ _)
  · exact absurd (h'.symm.trans h) (key _ _)
  · refine Subtype.ext ?_
    rw [← GlobalTheory.CharVal.conjP_conjP' P.1, ← GlobalTheory.CharVal.conjP_conjP' P'.1]
    exact congrArg conjPrime₂ (h.symm.trans h')
include hPr in

theorem T_mem_vT (P : Pr.vT u) : ((Pr.T u : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := hPr.vT_norm u P.1 P.2 ▸ Ideal.absNorm_mem _
theorem tauAt_sees (hX : X.AbelianUnramifiedExtensionConditions) {w : HeightOneSpectrum (𝓞 X.K)} (hw : ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal) (P : Pr.vT u) :
    SeesP w (tauAt hPr u w P) P.1 ∨ SeesPbar w (tauAt hPr u w P) P.1 := by
  have h : ∃ e : Pr.vT u ≃ X.Tau, ∀ P, SeesP w (e P) P.1 ∨ SeesPbar w (e P) P.1 := by
    choose t ht using fun P : Pr.vT u =>
      GlobalTheory.exists_comap_eq_or_eq_conj X hX _ (hPr.T_prime u) w P.1 hw (T_mem_vT hPr u P)
    have hb : Function.Bijective t := (Fintype.bijective_iff_injective_and_card t).2
      ⟨fun P P' e => eq_of_sees hPr u (ht P) (e ▸ ht P'), by rw [Fintype.card_coe, hPr.vT_card u]; rfl⟩
    exact ⟨Equiv.ofBijective t hb, ht⟩
  unfold tauAt
  rw [dif_pos h]
  exact h.choose_spec P
theorem seesP_tauAt (hX : X.AbelianUnramifiedExtensionConditions) {w : HeightOneSpectrum (𝓞 X.K)} (hs : seenC Pr u w) (P : Pr.vT u) :
    SeesP w (tauAt hPr u w P) P.1 := by
  obtain ⟨τ₀⟩ : Nonempty X.Tau := Fintype.card_pos_iff.1 hX.ok.f_pos
  have hw : ((Pr.T u : ℕ) : 𝓞 X.K) ∈ w.asIdeal := by
    rw [← map_natCast (X.embO τ₀), ← hPr.piT_norm u, map_mul]
    exact Ideal.mul_mem_right _ _ (hs τ₀)
  refine (tauAt_sees hPr u hX hw P).resolve_right fun h => conj_piT_notMem hPr u P ?_
  have h2 : Pr.piT u ∈ (pullW (tauAt hPr u w P) w).asIdeal := hs _
  rwa [show pullW _ w = conjPrime₂ P.1 from h] at h2
end Seen
section Br
variable {N n : ℕ}
def fockRatios (lam : DomWeight N) (sg : DomWeight n)
    (b : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ) : Set ℝ :=
  (fun f => Real.sqrt ((normFock sg (b f) (b f)).re / (normFock lam f f).re)) '' {f | f ∈ delSq ℂ N lam ∧ f ≠ 0}
def fockOpNorm (lam : DomWeight N) (sg : DomWeight n)
    (b : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ) : ℝ := sSup (fockRatios lam sg b)
def brNorm (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) : ℝ :=
  fockOpNorm lam sg (GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brOne ℂ hN lam sg)
variable (lam : DomWeight N) (sg : DomWeight n) (b : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
theorem normFock_self_re (f : MvPolynomial (Fin N × Fin N) ℂ) :
    (normFock lam f f).re = (fockS f f).re / (fockS (extremal ℂ N lam) (extremal ℂ N lam)).re := by
  obtain ⟨s, -, h'⟩ := GlobalTheory.IndefiniteRowSideFullHecke.TensorPlaceNorm.fockS_self_nonneg (extremal ℂ N lam)
  simp only [normFock, GlobalTheory.IndefiniteRowSideFullHecke.TensorPlaceNorm.fockF_eq_fockS, h', Complex.div_ofReal_re, Complex.ofReal_re]
theorem normFock_self_pos {f : MvPolynomial (Fin N × Fin N) ℂ} (hf : f ≠ 0) : 0 < (normFock lam f f).re := by
  rw [normFock_self_re]
  exact div_pos (GlobalTheory.TensorNormCompare.fockS_re_pos' hf) (GlobalTheory.TensorNormCompare.extremal_fock_pos lam)
theorem fockRatios_bddAbove : BddAbove (fockRatios lam sg b) := by
  haveI := GlobalTheory.TensorNormCompare.finiteDimensional_nablaSq lam
  obtain ⟨C, -, h⟩ := GlobalTheory.TensorNormCompare.exists_fock_bound (nablaSq ℂ N lam) (b ∘ₗ (nablaSq ℂ N lam).subtype)
  have h1 := GlobalTheory.TensorNormCompare.extremal_fock_pos lam
  have h2 := GlobalTheory.TensorNormCompare.extremal_fock_pos sg
  refine ⟨Real.sqrt (C * (fockS (extremal ℂ N lam) (extremal ℂ N lam)).re / (fockS (extremal ℂ n sg) (extremal ℂ n sg)).re), ?_⟩
  rintro _ ⟨f, ⟨hf, h0⟩, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have h3 : (fockS (b f) (b f)).re ≤ C * (fockS f f).re := h ⟨f, (nablaSq_eq_delSq ℂ lam).symm ▸ hf⟩
  rw [div_le_iff₀ (normFock_self_pos lam h0), normFock_self_re, normFock_self_re, div_le_iff₀ h2]
  refine h3.trans (le_of_eq ?_)
  field_simp
theorem fockRatios_nonempty : (fockRatios lam sg b).Nonempty :=
  ⟨_, extremal ℂ N lam, ⟨nablaSq_eq_delSq ℂ lam ▸ Formalism.GradedWeylDivisibility.hwMem ℂ N N le_rfl _ (natW_anti lam),
    Formalism.GradedWeylDivisibility.hwNe ℂ N N le_rfl lam.natW⟩, rfl⟩
theorem fockOpNorm_nonneg : 0 ≤ fockOpNorm lam sg b :=
  Real.sSup_nonneg (by rintro _ ⟨f, -, rfl⟩; exact Real.sqrt_nonneg _)
theorem fockOpNorm_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f ∈ delSq ℂ N lam, (normFock sg (b f) (b f)).re ≤ C ^ 2 * (normFock lam f f).re) : fockOpNorm lam sg b ≤ C := by
  refine csSup_le (fockRatios_nonempty lam sg b) ?_
  rintro _ ⟨f, ⟨hf, h0⟩, rfl⟩
  exact Real.sqrt_le_iff.2 ⟨hC, (div_le_iff₀ (normFock_self_pos lam h0)).2 (h f hf)⟩
example : fockOpNorm lam lam LinearMap.id = 1 := by
  refine le_antisymm (fockOpNorm_le _ _ _ zero_le_one fun f _ => by simp) ?_
  obtain ⟨_, f, ⟨hf, h0⟩, rfl⟩ := fockRatios_nonempty lam lam LinearMap.id
  have h := le_csSup (fockRatios_bddAbove lam lam LinearMap.id) ⟨f, ⟨hf, h0⟩, rfl⟩
  dsimp only at h
  rwa [LinearMap.id_apply, div_self (normFock_self_pos lam h0).ne', Real.sqrt_one] at h
end Br
section Conj
variable {K : Type} [Field K] [NumberField K] (σ₀ s : K →+* ℂ)
theorem emb_mem_Qbar (x : K) : σ₀ x ∈ TaylorLogMetric.Qbar :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom σ₀.toRatAlgHom)
theorem exists_embQbar : ∃ ρ : TaylorLogMetric.Qbar →ₐ[ℚ] ℂ, ∀ x : K, StandardLatticesGL3.cj TaylorLogMetric.Qbar ρ (σ₀ x) = s x := by
  obtain ⟨ρ, h⟩ := GlobalTheory.ThetaConj.exists_cj_Qbar_eq (GlobalTheory.Glob.imM σ₀) (GlobalTheory.Glob.rhoOf σ₀ s)
  refine ⟨ρ, fun x => ?_⟩
  rw [← h _ (emb_mem_Qbar σ₀ x) ⟨x, rfl⟩, GlobalTheory.ThetaConj.cj_of_mem (GlobalTheory.Glob.imM σ₀) _ (x := σ₀ x) ⟨x, rfl⟩]
  exact GlobalTheory.Glob.rhoOf_imEquiv σ₀ s x
open Classical in

def embQbar : TaylorLogMetric.Qbar →ₐ[ℚ] ℂ := if s = σ₀ then TaylorLogMetric.Qbar.val else (exists_embQbar σ₀ s).choose
variable {ι : Type} [Fintype ι] {a b : ℕ}
def taylorC (G : VCx ι a b → ℂ) (m : DVar ι a b →₀ ℕ) : ℂ := derivAt0 G m / m.prod fun _ n => (n.factorial : ℂ)
def monoC (m : DVar ι a b →₀ ℕ) (z : VCx ι a b) : ℂ := m.prod fun k n => z k.1 k.2.1 k.2.2 ^ n
def serConj (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (G : VCx ι a b → ℂ) : VCx ι a b → ℂ :=
  fun z => ∑' m : DVar ι a b →₀ ℕ, ρ (TaylorLogMetric.liftM M (taylorC G m)) * monoC m z
def meanSq (sc : ℝ) (La : AddSubgroup (VCx ι a b)) (G : VCx ι a b → ℂ) : ℝ :=
  ⨍ z in Classical.epsilon (fun Fd => MeasureTheory.IsAddFundamentalDomain La Fd MeasureTheory.volume),
    ‖G z‖ ^ 2 * Real.exp (-Real.pi * (HV sc z z).re)
end Conj
section Free
variable {X : Fields} (A : Amb X) {a b : ℕ}
def curveLat : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ (τ : X.Tau) (c : 𝓞 X.E), (c : X.E) ∈ X.Kq ∧ w = A.δ * X.embC A.σ₀ τ c}
def curveConj (s : X.K →+* ℂ) : AddSubgroup ℂ := TaylorLogMetric.lamConj TaylorLogMetric.Qbar (embQbar A.σ₀ s) (curveLat A)
def perLat (Λ : AddSubgroup ℂ) (s : X.K →+* ℂ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) :
    AddSubgroup (VCx X.Tau a b) :=
  AddSubgroup.closure {z | ∃ w ∈ Λ, ∃ x ∈ perO A.AA N N', z = embH (X.embC s) w x}
def scConj (s : X.K →+* ℂ) : ℝ := A.sc * TaylorLogMetric.area (curveLat A) / TaylorLogMetric.area (curveConj A s)
def conjNormSq (s : X.K →+* ℂ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (G : VCx X.Tau a b → ℂ) : ℝ :=
  meanSq (scConj A s) (perLat A (curveConj A s) s N N') (serConj TaylorLogMetric.Qbar (embQbar A.σ₀ s) G)
def eNorm (s : X.K →+* ℂ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) : ℝ :=
  Real.sqrt (conjNormSq A s N N' (A.e a b N N'))
theorem eNorm_nonneg (s : X.K →+* ℂ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) :
    0 ≤ eNorm A s N N' := Real.sqrt_nonneg _
end Free
section Input
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K))) (u : Pr.Word)
  (rho : ∀ i (b : Idx sel mu L i), (stepAt sel mu cst L Tp u i).D b → ℂ)
  (rho' : ∀ i (b : Idx sel mu L (i + 1)), (stepAt sel mu cst L Tp u (i + 1)).D b → ℂ) (cD : X.Tau → ℂ)
  (Th : ∀ i (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1)), (stepAt sel mu cst L Tp u i).D b →
    (stepAt sel mu cst L Tp u (i + 1)).D b' → VCx X.Tau (R.N i) (R.N (i + 1)) → ℂ)
  (xi0 : X.E) (du : ℕ) (Ds Gp : ℝ)
def atAt : AtIn (chainAt sel mu cst L Tp u rho rho' cD Th) where
  T := Pr.T u
  ST := Pr.vT u
  A := tdatAt sel mu cst L Tp u
  psi P := psiWeil P.1 xi0
  duStar := du
  Dstar := Ds
  GamP := Gp
variable (hPr : Pr.Ok) (W : Wts X Pr.Word R) (A : Amb X) {Pl : Rows.Places X.K} (plEq : Pl.Pl ≃ HeightOneSpectrum (𝓞 X.K))
open Classical in

def fmAt : FmIn (atAt sel mu cst L Tp u rho rho' cD Th xi0 du Ds Gp) Pl where
  tauOf w := tauAt hPr u (plEq w)
  seenP w := decide (seenC Pr u (plEq w))
  beOn τ := brNorm (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ)
  beOn_nonneg _ := fockOpNorm_nonneg _ _ _
  thFree i s c c' := eNorm A s (GStep.rep (stepAt sel mu cst L Tp u i) c).1.1.deco.1.N
    (GStep.rep (stepAt sel mu cst L Tp u (i + 1)) c').1.1.deco.1.N
  thFree_nonneg _ _ _ _ := eNorm_nonneg _ _ _ _
section Val
variable (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (plEq w) x : ℤ) : WithTop ℤ))
include hval
end Val
end Input
section Same
variable {X : Fields} {Pr : Primes X} (hX : X.Ok) (hPr : Pr.Ok) {ξ : X.E} (hK : ξ ∈ X.Kq)
include hX hPr hK
theorem exists_int_red (u : Pr.Word) (hi : ∀ P : Pr.vT u, IntAt P.1 ξ) : ∃ c : ℤ, ∀ P : Pr.vT u, redP P.1 ξ = (c : Res P.1) := by
  have hp := hPr.T_prime u
  by_cases h0 : IsEmpty (Pr.vT u)
  · exact ⟨0, h0.elim⟩
  obtain ⟨P₀⟩ := not_isEmpty_iff.1 h0
  have hbar : ((X.conjO (Pr.piT u) : 𝓞 X.E) : X.E) ∈ X.Kq := fun τ τ' => by
    show X.emb τ (star ((Pr.piT u : 𝓞 X.E) : X.E)) = X.emb τ' (star ((Pr.piT u : 𝓞 X.E) : X.E))
    rw [hX.emb_star, hX.emb_star, hPr.piT_Kq u τ τ']
  have hint : ∀ (y : 𝓞 X.E) (hy : (y : X.E) ∈ X.Kq), ∃ a : 𝓞 X.Kq, RingOfIntegers.mapRingHom X.Kq.subtype a = y :=
    fun y hy => ⟨⟨⟨y, hy⟩, (isIntegral_algHom_iff X.Kq.subtype.toIntAlgHom X.Kq.subtype.injective).1 y.isIntegral_coe⟩, rfl⟩
  obtain ⟨b, hb⟩ := hint _ (hPr.piT_Kq u)
  obtain ⟨a, ha⟩ := hint _ hbar
  have hab : a * b = (Pr.T u : 𝓞 X.Kq) := RingOfIntegers.ext (X.Kq.subtype.injective (by
    have := congrArg (fun z : 𝓞 X.E => (z : X.E)) (show RingOfIntegers.mapRingHom X.Kq.subtype (a * b) =
      RingOfIntegers.mapRingHom X.Kq.subtype (Pr.T u) by rw [map_mul, ha, hb, map_natCast, mul_comm, hPr.piT_norm])
    exact this))
  have hnu : ¬ IsUnit (Pr.piT u) := fun h => P₀.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (decoFin_mem_of_mem_divs P₀.2) h)
  have hN := GlobalTheory.TrueChars.absNorm_span_of_mul_eq hX.quad hp hab
    (fun h => hnu (cO_cO (Pr.piT u) ▸ (ha ▸ h.map (RingOfIntegers.mapRingHom X.Kq.subtype) : IsUnit (X.conjO (Pr.piT u))).map X.conjO))
    (fun h => hnu (hb ▸ h.map (RingOfIntegers.mapRingHom X.Kq.subtype)))
  obtain ⟨n, d, hd, h⟩ := GlobalTheory.TrueChars.exists_nat_red X.Kq.subtype hp hN ⟨ξ, hK⟩
  rw [hb] at hd h
  obtain ⟨c, hc⟩ := exists_intCast_res hp (hPr.vT_norm u P₀.1 P₀.2) (redP P₀.1 ξ)
  have tr : ∀ (P : Pr.vT u) (x y : ℕ), (x : Res P₀.1) * redP P₀.1 ξ = y → (x : Res P.1) * (c : Res P.1) = y := fun P x y e => by
    have e1 : ((x * c - y : ℤ) : Res P₀.1) = 0 := by push_cast; rw [hc, e, sub_self]
    rw [CharP.intCast_eq_zero_iff _ (resCh P₀.1), resCh_eq hp (hPr.vT_norm u P₀.1 P₀.2), ← resCh_eq hp (hPr.vT_norm u P.1 P.2),
      ← CharP.intCast_eq_zero_iff (Res P.1)] at e1
    push_cast at e1
    exact sub_eq_zero.1 e1
  refine ⟨c, fun P => ?_⟩
  have m := fun P : Pr.vT u => decoFin_mem_of_mem_divs P.2
  rcases h with h | h
  · exact mul_left_cancel₀ (hd _ (m P)) ((h _ (m P) (hi P)).trans (tr P _ _ (h _ (m P₀) (hi P₀))).symm)
  · have h1 := h _ (m P) (hi P)
    exact mul_left_cancel₀ (fun e : (n : Res P.1) = 0 => hd _ (m P) (by rw [← h1, e, zero_mul]))
      (h1.trans (tr P _ _ (h _ (m P₀) (hi P₀))).symm)
theorem psiWeil_same (u : Pr.Word) (hi : ∀ P : Pr.vT u, IntAt P.1 ξ) (P P' : Pr.vT u) (a : ℤ) :
    psiWeil P.1 ξ (a : Res P.1) = psiWeil P'.1 ξ (a : Res P'.1) := by
  obtain ⟨c, hc⟩ := exists_int_red hX hPr hK u hi
  rw [psiWeil_apply (hPr.T_prime u) (hPr.vT_norm u P.1 P.2) ξ _ (c * a) (by rw [hc]; push_cast; rfl),
    psiWeil_apply (hPr.T_prime u) (hPr.vT_norm u P'.1 P'.2) ξ _ (c * a) (by rw [hc]; push_cast; rfl)]
theorem exists_charT (σ₀ : X.K →+* ℂ) (hr : ∀ u (z : ℂ), z ^ Pr.T u = 1 → ∃ y, σ₀ y = z) (hu : ∀ u, XiUnitAt (Pr.vT u) ξ) :
    ∃ Ps : CharT X Pr, Ps.Ok ∧ ∀ u P c, σ₀ (Ps.psiT u P c) = psiWeil P.1 ξ c := by
  have h : ∀ u (P : Pr.vT u) (c : Multiplicative (Res P.1)), ∃ y, σ₀ y = (psiWeil P.1 ξ).toMonoidHom c := fun u P c =>
    hr u _ (resCh_eq (hPr.T_prime u) (hPr.vT_norm u P.1 P.2) ▸ psiWeil_pow ξ c.toAdd)
  let Ps : CharT X Pr := ⟨fun u P => AddChar.toMonoidHomEquiv.symm (GlobalTheory.TrueChars.liftHom σ₀ _ (h u P))⟩
  have hs : ∀ u P c, σ₀ (Ps.psiT u P c) = psiWeil P.1 ξ c := fun u P c =>
    GlobalTheory.TrueChars.liftHom_spec σ₀ _ (h u P) (Multiplicative.ofAdd c)
  refine ⟨Ps, ⟨fun u P e => psiWeil_ne_one (hu u P).2 (AddChar.ext _ _ fun c => ?_), fun u P P' a => σ₀.injective ?_⟩, hs⟩
  · rw [← hs, e, AddChar.one_apply, AddChar.one_apply, map_one]
  · rw [hs, hs]
    exact psiWeil_same hX hPr hK u (fun P => (hu u P).1) P P' a
end Same
section OverBase
variable (B : Base)
theorem hermitianCodeWord_weil_element_mem_quadraticField : B.host.xi0 ∈ B.fields.Kq := by
  rw [FieldsLaws.mem_Kq_iff]
  exact div_mem (neg_mem (one_mem _)) (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ _))
theorem xiUnitAt_vT (X : PreX B.toPre) (u : B.Word) : XiUnitAt (X := B.fields) ((B.primes X).vT u) B.host.xi0 := by
  intro P
  have hsq := B.host.sqrtMinusD_sq
  have hint : IsIntegral ℤ B.host.sqrtMinusD := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hsq]
    exact (isIntegral_natCast _).neg
  let r : 𝓞 B.host.E := ⟨_, hint⟩
  have hr2 : r ^ 2 = -(B.host.d : 𝓞 B.host.E) := RingOfIntegers.ext (by
    rw [← map_natCast (algebraMap (𝓞 B.host.E) B.host.E), ← map_neg] at hsq
    exact hsq)
  have hT := T_mem_vT (GlobalTheory.BasePrimes.primes_ok B X).1 u P
  have hcop : Nat.Coprime (B.T u) B.host.d := by
    have h1 : Nat.Coprime (B.T u) (B.host.QS * B.host.q * B.host.d) := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, B.T_cond u, Nat.gcd_one_left]
    exact h1.coprime_dvd_right (Dvd.intro_left _ rfl)
  have hr : r ∉ P.1.asIdeal := fun h => by
    have h1 : (B.host.d : 𝓞 B.host.E) ∈ P.1.asIdeal := by
      rw [← neg_mem_iff, ← hr2]
      exact Ideal.pow_mem_of_mem _ h 2 two_pos
    obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom (𝓞 B.host.E))
    refine one_notMem P.1 ?_
    rw [← e]
    exact add_mem (Ideal.mul_mem_left _ _ (by simpa using hT)) (Ideal.mul_mem_left _ _ (by simpa using h1))
  have h0 : B.host.sqrtMinusD ≠ 0 := fun e => hr (by rw [show r = 0 from RingOfIntegers.ext e]; exact zero_mem _)
  have e : algebraMap (𝓞 B.host.E) B.host.E r * B.host.xi0 = algebraMap (𝓞 B.host.E) B.host.E (-1) := by
    show B.host.sqrtMinusD * B.host.xi0 = _
    rw [Host.xi0, B.ccK_top, Ideal.absNorm_top, map_neg, map_one]
    field_simp
    simp
  refine ⟨⟨-1, r, hr, e⟩, fun h => ?_⟩
  have h2 := reduction_spec P.1 hr e
  rw [show redP P.1 B.host.xi0 = 0 from h, mul_zero, map_neg, map_one] at h2
  exact one_ne_zero (neg_eq_zero.1 h2.symm)
variable (J : AmbIn B.host) (χ : Submodule (𝓞 B.host.E) B.host.E → ℂ)
variable (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (N : NStage B C W) (G : GJStage B C)
abbrev torAt (s : B.LL →+* ℂ) : TaylorLogMetric.Tor (assemble B C W V S N G) :=
  TaylorLogMetric.torConj _ (TaylorLogMetric.tor0 (assemble B C W V S N G) ⊤ J.δ) TaylorLogMetric.Qbar (embQbar B.embLL s)
variable {J}
end OverBase
example {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {T : ℕ} (hT : T.Prime)
    (h : Ideal.absNorm P.asIdeal = T) : psiWeil P 1 1 = Complex.exp (2 * Real.pi * Complex.I / (T : ℂ)) := by
  have := psiWeil_apply hT h 1 1 1 (by
    rw [← map_one (algebraMap (𝓞 E) E), reduction_coe]
    simp)
  simpa using this
example (B : Base) (X : PreX B.toPre) (u : B.Word) (P : (B.primes X).vT u) : psiWeil P.1 B.host.xi0 ≠ 1 :=
  psiWeil_ne_one (xiUnitAt_vT B X u P).2
example (B : Base) (X : PreX B.toPre) :
    ∃ Ps : CharT B.fields (B.primes X), Ps.Ok ∧ ∀ u P c, B.embLL (Ps.psiT u P c) = psiWeil P.1 B.host.xi0 c :=
  exists_charT (FieldsLaws.fields_ok B) (GlobalTheory.BasePrimes.primes_ok B X).1 (hermitianCodeWord_weil_element_mem_quadraticField B) B.embLL
    (fun u z hz => by
      obtain ⟨y, hy⟩ := B.roots_LL u
      have h0 := (B.T_prime u).ne_zero
      exact GlobalTheory.TrueChars.roots_of_isPrimitiveRoot B.embLL h0
        ((hy ▸ Complex.isPrimitiveRoot_exp _ h0 : IsPrimitiveRoot (B.embLL y) _).of_map_of_injective B.embLL.injective) z hz)
    (xiUnitAt_vT B X)
example {X : Fields} {Pr : Primes X} (hX : X.AbelianUnramifiedExtensionConditions) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hs : seenC Pr u w) (P : Pr.vT u) : pullW (tauAt hPr u w P) w = P.1 := seesP_tauAt hPr u hX hs P
end GlobalTheory.Mem.Col2
end


