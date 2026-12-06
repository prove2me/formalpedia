-- Prove2me | solution 1 for GlobalTheory.HolDict.exists_equiv_of_holFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:23.234721+00:00
-- url     : https://prove2.me/submissions/4dc4f151-e0b7-4f0d-8ab6-4d4d06aceae2

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_de.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricIntertwinerOfMatrixCoeffEq
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicTypeStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOneStatement
import Definitions.hex_28.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDiscreteSeriesModelsUnitarilyEquivale
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_HolDict_OrthFr_dets
import Theorems.hex_ab.hex_07.Thm_GlobalTheory_HolDict_uh_of_gram_eq
import Theorems.hex_ef.hex_c6.Thm_GlobalTheory_HolDict_OrthFr_tor_mem
import Theorems.hex_28.hex_06.Thm_GlobalTheory_HolDict_inner_eigen_of_norm
import Theorems.hex_19.hex_84.Thm_GlobalTheory_HolDict_HolFn_sub
import Theorems.hex_dd.hex_0a.Thm_GlobalTheory_HolDict_HolFn_conj
import Theorems.hex_e2.hex_00.Thm_GlobalTheory_HolDict_exists_equiv_of_coef_eq
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_de.Thm_GlobalTheory_HolDict_HolOf_uh_inv
import Theorems.hex_b1.hex_25.Thm_GlobalTheory_HolDict_HolOf_uh_mul
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_HolDict_Lowering_tor_mem
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_ea.hex_d6.Thm_GlobalTheory_T_holomorphicType_eq_zero_of_torus_law_at_one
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict
namespace GlobalTheory.HolDict
theorem _root_.solution {n : ℕ} {ι : Type} [Fintype ι] {Hm : ι → Mt n} {q : ι → ℕ} {x x' : ι → Mt n}
    {w : ι → Fin n → ℤ} {H H' : ι → Type} [∀ τ, NormedAddCommGroup (H τ)] [∀ τ, InnerProductSpace ℂ (H τ)]
    [∀ τ, CompleteSpace (H τ)] [∀ τ, NormedAddCommGroup (H' τ)] [∀ τ, InnerProductSpace ℂ (H' τ)] [∀ τ, CompleteSpace (H' τ)]
    {σ : ∀ τ, Mt n → (H τ →L[ℂ] H τ)} {σ' : ∀ τ, Mt n → (H' τ →L[ℂ] H' τ)}
    (h : ∀ τ, IsURepOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ τ)) (h' : ∀ τ, IsURepOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ' τ))
    (hi : ∀ τ, IsIrredOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ τ)) (hi' : ∀ τ, IsIrredOn (Formalism.QuantumDeterminants.UH (Hm τ)) (σ' τ))
    (ho : ∀ τ, OrthFr (Hm τ) (q τ) (x τ)) (ho' : ∀ τ, OrthFr (Hm τ) (q τ) (x' τ))
    {v : ∀ τ, H τ} {v' : ∀ τ, H' τ} (hv : ∀ τ, ‖v τ‖ = 1) (hv' : ∀ τ, ‖v' τ‖ = 1)
    (hf : HolFn Hm q x w fun u => ∏ τ, ⟪v τ, σ τ (u τ) (v τ)⟫_ℂ)
    (hf' : HolFn Hm q x' w fun u => ∏ τ, ⟪v' τ, σ' τ (u τ) (v' τ)⟫_ℂ)
    (ht : ∀ s τ, σ τ (torEl x s τ) (v τ) = (∏ a, Complex.exp ((s τ a : ℂ) * Complex.I) ^ w τ a) • v τ)
    (ht' : ∀ s τ, σ' τ (torEl x' s τ) (v' τ) = (∏ a, Complex.exp ((s τ a : ℂ) * Complex.I) ^ w τ a) • v' τ) (τ : ι) :
    ∃ U : H' τ ≃ₗᵢ[ℂ] H τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (Hm τ), ∀ y, U (σ' τ g y) = σ τ g (U y) := by
  classical
  have hH : ∀ τ, (Hm τ).det ≠ 0 := fun τ => (ho τ).dets.2
  have hxu : ∀ τ, IsUnit (x τ).det := fun τ => isUnit_iff_ne_zero.2 (ho τ).dets.1
  obtain ⟨g, hg, hx⟩ : ∃ g ∈ UG Hm, ∀ τ, x' τ = g τ * x τ :=
    ⟨fun τ => x' τ * (x τ)⁻¹, fun τ => uh_of_gram_eq (ho τ).dets.1 ((ho' τ).2.trans (ho τ).2.symm),
      fun τ => (Matrix.nonsing_inv_mul_cancel_right _ _ (hxu τ)).symm⟩
  have hgu : ∀ τ, IsUnit (g τ).det := fun τ => uh_det_isUnit (hH τ) (hg τ)
  have hgi : ∀ τ, (g τ)⁻¹ ∈ Formalism.QuantumDeterminants.UH (Hm τ) := fun τ => uh_inv (hH τ) (hg τ)
  have one : ∀ τ, ⟪v τ, σ τ 1 (v τ)⟫_ℂ = 1 := fun τ => by
    rw [(h τ).1.1, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, hv]; simp
  have one' : ∀ τ, ⟪v' τ, σ' τ (g τ * 1 * (g τ)⁻¹) (v' τ)⟫_ℂ = 1 := fun τ => by
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ (hgu τ), (h' τ).1.1, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K, hv']; simp
  have key := GlobalTheory.T.holomorphicType_eq_zero_of_torus_law_at_one n ι Hm q x w ho _ (hf.sub (hf'.conj hH hg hx)) (by
    intro u hu s
    have e1 : ∀ τ, ⟪v τ, σ τ ((torEl x s * u) τ) (v τ)⟫_ℂ =
        (∏ a, Complex.exp ((s τ a : ℂ) * Complex.I) ^ w τ a) * ⟪v τ, σ τ (u τ) (v τ)⟫_ℂ := fun τ => by
      have hm : torEl x s τ ∈ Formalism.QuantumDeterminants.UH (Hm τ) := (ho τ).tor_mem (s τ)
      rw [Pi.mul_apply, (h τ).1.2 _ hm _ (hu τ), ContinuousLinearMap.comp_apply]
      exact inner_eigen_of_norm _ ((h τ).2.1 _ hm) (hv τ) (ht s τ) _
    have e2 : ∀ τ, ⟪v' τ, σ' τ (g τ * (torEl x s * u) τ * (g τ)⁻¹) (v' τ)⟫_ℂ =
        (∏ a, Complex.exp ((s τ a : ℂ) * Complex.I) ^ w τ a) * ⟪v' τ, σ' τ (g τ * u τ * (g τ)⁻¹) (v' τ)⟫_ℂ := fun τ => by
      have hm : torEl x' s τ ∈ Formalism.QuantumDeterminants.UH (Hm τ) := (ho' τ).tor_mem (s τ)
      have e : g τ * (torEl x s * u) τ * (g τ)⁻¹ = torEl x' s τ * (g τ * u τ * (g τ)⁻¹) := by
        simp only [Pi.mul_apply, torEl, hx τ, Matrix.mul_inv_rev, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul_cancel_left _ _ (hgu τ)]
      rw [e, (h' τ).1.2 _ hm _ (uh_mul (uh_mul (hg τ) (hu τ)) (hgi τ)), ContinuousLinearMap.comp_apply]
      exact inner_eigen_of_norm _ ((h' τ).2.1 _ hm) (hv' τ) (ht' s τ) _
    simp only [e1, e2, Finset.prod_mul_distrib, torCh, mul_sub]) (by
    simp only [Pi.one_apply, one, one', Finset.prod_const_one, sub_self])
  have hne : ∀ {E : Type} [NormedAddCommGroup E] {y : E}, ‖y‖ = 1 → y ≠ 0 := fun {E} _ {y} hy h0 => by
    simp [h0] at hy
  refine exists_equiv_of_coef_eq (hH τ) (h τ) (h' τ) (hi τ) (hi' τ) (v := v τ) (v' := σ' τ (g τ)⁻¹ (v' τ)) (hne (hv τ))
    (hne (((h' τ).2.1 _ (hgi τ) _).trans (hv' τ))) fun a ha => ?_
  have hu : Function.update (1 : ι → Mt n) τ a ∈ UG Hm := fun ρ => by
    by_cases hρ : ρ = τ
    · subst hρ; rw [Function.update_self]; exact ha
    · rw [Function.update_of_ne hρ]; exact uh_one
  have k := sub_eq_zero.1 (key _ hu)
  simp only [] at k
  rw [Finset.prod_eq_single τ (fun ρ _ hρ => by rw [Function.update_of_ne hρ]; exact one ρ) (by simp),
    Finset.prod_eq_single τ (fun ρ _ hρ => by rw [Function.update_of_ne hρ]; exact one' ρ) (by simp),
    Function.update_self] at k
  rw [k, (h' τ).1.2 _ (uh_mul (hg τ) ha) _ (hgi τ), (h' τ).1.2 _ (hg τ) _ ha,
    ← (LinearMap.norm_map_iff_inner_map_map (σ' τ (g τ))).1 ((h' τ).2.1 _ (hg τ)) (σ' τ (g τ)⁻¹ (v' τ)),
    ← ContinuousLinearMap.comp_apply (σ' τ (g τ)) (σ' τ (g τ)⁻¹), ← (h' τ).1.2 _ (hg τ) _ (hgi τ),
    Matrix.mul_nonsing_inv _ (hgu τ), (h' τ).1.1]
  rfl
end GlobalTheory.HolDict
