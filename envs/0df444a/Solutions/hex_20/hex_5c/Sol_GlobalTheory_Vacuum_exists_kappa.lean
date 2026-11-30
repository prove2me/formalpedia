-- Prove2me | solution 1 for GlobalTheory.Vacuum.exists_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:19.713696+00:00
-- url     : https://prove2.me/submissions/1b1db77c-d42a-454b-95d8-6ffd92e59b48

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTaylorCoeffsAlgebraicAtComplexMultiplicatioStatement
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_3e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDetStatement
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExistStatement
import Definitions.hex_f9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasisStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_c0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValuesStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetAverageProdFundamentalDomainPlaneLatticePowStatement
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalBasisLatticeIndexCoprimeStatement
import Definitions.hex_16.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorPowFractionalIdealNonarchSizeStatement
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDeterminantIdealHermitianLatticeBasisStatement
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOneStatement
import Definitions.hex_bd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqMulGaussianLatticeTranslateEqShifted
import Theorems.hex_29.hex_7a.Thm_GlobalTheory_Vacuum_lamC_coe
import Theorems.hex_48.hex_56.Thm_GlobalTheory_Vacuum_mem_Qbar_of_pow
import Theorems.hex_35.hex_06.Thm_GlobalTheory_Vacuum_norm_int_le
import Theorems.hex_30.hex_3c.Thm_GlobalTheory_Vacuum_norm_nat_coprime
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_28.hex_ea.Thm_GlobalTheory_T_exists_determinantIdeal_hermitianLattice_basis
import Theorems.hex_f4.hex_3a.Thm_GlobalTheory_T_exists_generator_pow_fractionalIdeal_nonarch_size
import Theorems.hex_0d.hex_07.Thm_GlobalTheory_T_hermitian_pairing_integral_values
import Theorems.hex_5b.hex_35.Thm_GlobalTheory_T_orthonormalTransition_det_mul_conj_eq_one
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.Vacuum
namespace GlobalTheory.Vacuum
theorem _root_.solution (D : D7) (N N' r : ℕ) (b₀ : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hb₀ : OnB D b₀)
    (hl₀ : LocBasis D 2 (YYl D (stdL D N) (stdL D N')) b₀) (hS : SD D (stdL D N)) (hS' : SD D (stdL D N')) :
    ∃ κ : ℂ, Mod1All κ ∧ ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
      (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), OnB D b →
      LocBasis D p (YYl D (stdL D N) (stdL D N')) b →
      ‖lamC lam κ‖ ^ 2 =
        ‖lam (phiQ D (((Matrix.of fun i j => hYY D (b j) (b₀ i)).det : D.host.K) : D.host.E))‖ := by
  have hG := (GlobalTheory.InducedType.induced_type D).1
  obtain ⟨I, hI, hloc⟩ := GlobalTheory.T.exists_determinantIdeal_hermitianLattice_basis D N N' r _ b₀ (GlobalTheory.T.hermitian_pairing_integral_values D N N' _ _ hS hS') (fun i => by
    obtain ⟨s, hs, h⟩ := hl₀.2.1 i
    refine ⟨s, Nat.pos_of_ne_zero ?_, h⟩
    rintro rfl
    simp at hs)
  have hI0 : I ≠ ⊥ := by
    obtain ⟨⟨s, hs, h⟩, -⟩ := hloc 2 b₀ hl₀
    rintro rfl
    have hu := GlobalTheory.T.orthonormalTransition_det_mul_conj_eq_one D hG N N' r b₀ b₀ hb₀ hb₀
    rw [Submodule.mem_bot, mul_eq_zero] at h
    rcases h with h | h
    · have : s = 0 := by exact_mod_cast h
      subst this; simp at hs
    · rw [h] at hu; simp at hu
  obtain ⟨h, α, hh, hα, hv⟩ := GlobalTheory.T.exists_generator_pow_fractionalIdeal_nonarch_size D.host.K I hI0 hI
  have hαE : (α : D.host.E) ≠ 0 := by simpa using hα
  have hαE' : D.host.conj (α : D.host.E) ≠ 0 := by simpa using hα
  set β : Qbar := phiQ D ((α : D.host.E) / D.host.conj (α : D.host.E)) with hβ
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (β : ℂ) (n := 4 * h) (by omega)
  have hκQ : κ ∈ Qbar := mem_Qbar_of_pow (n := 4 * h) (by omega) (hκ ▸ β.2)
  have hκ' : (⟨κ, hκQ⟩ : Qbar) ^ (4 * h) = β := Subtype.ext (by simpa using hκ)
  refine ⟨κ, ⟨hκQ, fun σ => ?_⟩, fun p _ lam b hb hl => ?_⟩
  · have h1 : ‖σ β‖ = 1 := by
      have := D.host.conjE_apply (σ.comp (phiQ D)) (α : D.host.E)
      have h2 : σ β = (σ.comp (phiQ D)) (α : D.host.E) / (σ.comp (phiQ D)) (D.host.conj (α : D.host.E)) := by
        rw [← map_div₀]; rfl
      have h3 : (σ.comp (phiQ D)) (D.host.conj (α : D.host.E)) =
          (starRingEnd ℂ) ((σ.comp (phiQ D)) (α : D.host.E)) := this
      rw [h2, h3, norm_div, Complex.norm_conj, div_self]
      simpa using hα
    rw [← hκ', map_pow, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  · set u : D.host.K := (Matrix.of fun i j => hYY D (b j) (b₀ i)).det
    obtain ⟨⟨s, hs, hsu⟩, hx⟩ := hloc p b hl
    have key : ∀ f : D.host.K →+* ℂ_[p], ‖f α‖ = ‖f u‖ ^ h := by
      intro f
      let v : D.host.K →*₀ ℝ := (normHom (α := ℂ_[p])).comp f.toMonoidWithZeroHom
      have hv' : ∀ x, v x = ‖f x‖ := fun x => rfl
      have h1 : v ((s : D.host.K) * u) = ‖f u‖ := by
        rw [hv', map_mul, norm_mul, map_natCast, norm_nat_coprime hs, one_mul]
      rw [← h1, ← hv']
      refine hv v (fun x => norm_nonneg (f x)) (fun x y => ?_) (fun c => norm_int_le f c) _ hsu fun x hxI => ?_
      · simp only [hv', map_add]; exact IsUltrametricDist.norm_add_le_max _ _
      · obtain ⟨s', c, hs', e⟩ := hx x hxI
        rw [h1, hv']
        have h2 := congrArg (fun y => ‖f y‖) e
        simp only [map_mul, norm_mul, map_natCast, norm_nat_coprime hs', one_mul] at h2
        rw [h2]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_int_le f c)
    have k1 := key ((lam.comp (phiQ D)).comp (algebraMap D.host.K D.host.E))
    have k2 := key (((lam.comp (phiQ D)).comp D.host.conj.toRingEquiv.toRingHom).comp
      (algebraMap D.host.K D.host.E))
    have hu := congrArg (fun y => ‖lam (phiQ D y)‖) (GlobalTheory.T.orthonormalTransition_det_mul_conj_eq_one D hG N N' r b₀ b hb₀ hb)
    simp only [map_mul, norm_mul, map_one, norm_one] at hu
    change ‖lam (phiQ D (α : D.host.E))‖ = ‖lam (phiQ D (u : D.host.E))‖ ^ h at k1
    change ‖lam (phiQ D (D.host.conj (α : D.host.E)))‖ = ‖lam (phiQ D (D.host.conj (u : D.host.E)))‖ ^ h at k2
    change ‖lam (phiQ D (u : D.host.E))‖ * ‖lam (phiQ D (D.host.conj (u : D.host.E)))‖ = 1 at hu
    have h3 : ‖lam ⟨κ, hκQ⟩‖ ^ (4 * h) = ‖lam (phiQ D (u : D.host.E))‖ ^ (2 * h) := by
      rw [← norm_pow, ← map_pow, hκ', hβ, map_div₀, map_div₀, norm_div, k1, k2, ← div_pow,
        eq_inv_of_mul_eq_one_right hu, div_inv_eq_mul, pow_mul, sq]
    rw [show lamC lam κ = lam ⟨κ, hκQ⟩ from lamC_coe lam ⟨κ, hκQ⟩]
    refine (pow_left_inj₀ (by positivity) (norm_nonneg _) (n := 2 * h) (by omega)).1 ?_
    rw [← h3, ← pow_mul]; congr 1; ring
end GlobalTheory.Vacuum
