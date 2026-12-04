-- Prove2me | solution 1 for GlobalTheory.HolDict.GelfScalar.gelfRep_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:31:30.434396+00:00
-- url     : https://prove2.me/submissions/b5b90c3c-159a-4f85-b65b-23f62a606b26

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
import Definitions.hex_ef.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandInvariantsActByScalarsHighestWeight
import Theorems.hex_89.hex_70.Thm_GlobalTheory_HolDict_GelfScalar_trace_opM_pow
import Theorems.hex_da.hex_28.Thm_GlobalTheory_HolDict_GelfScalar_glRel_opM
import Theorems.hex_e0.hex_bb.Thm_GlobalTheory_HolDict_GelfScalar_pow_intertwine
import Theorems.hex_3c.hex_ca.Thm_GlobalTheory_HolDict_GelfScalar_pow_adjoint
import Theorems.hex_04.hex_59.Thm_GlobalTheory_HolDict_GelfScalar_dEnd_coe
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_HolDict_GelfScalar_gelfRep_eq
import Theorems.hex_00.hex_45.Thm_GlobalTheory_HolDict_GelfScalar_eq_zero_of_inner_orbit
import Theorems.hex_7c.hex_57.Thm_GlobalTheory_HolDict_GelfScalar_orthFr_facts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_98.hex_80.Thm_GlobalTheory_Mem_GelfCheck_trace_pow_apply
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_d6.hex_66.Thm_GlobalTheory_SmVec_isUnit_of_mem_UH
import Theorems.hex_9a.hex_d2.Thm_GlobalTheory_SmVec_rep_mem
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_d4.hex_3c.Thm_GlobalTheory_T_complexifiedDerivedAction_isLieAction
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.GelfScalar
namespace GlobalTheory.HolDict.GelfScalar
theorem _root_.solution : ∀ (n : ℕ) (Hm : Mt n) (q : ℕ) (x₀ : Mt n) (w : Fin n → ℤ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mt n → (H →L[ℂ] H)), OrthFr Hm q x₀ → IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ → IsIrredOn (Formalism.QuantumDeterminants.UH Hm) σ → ∀ v₀, v₀ ≠ 0 → SmoothVec (lieH Hm) σ v₀ → (∀ a c : Fin n, a ≤ c → dRepC Hm σ (x₀ * Matrix.single a c 1 * x₀⁻¹) v₀ = if a = c then (w a : ℂ) • v₀ else 0) → ∀ k, ∃ c : ℂ, ∀ v, SmoothVec (lieH Hm) σ v → gelfRep Hm σ k v = c • v := by
  intro n Hm q x₀ w H _ _ _ σ hfr hσ hi v₀ hv₀ hsm hw k
  obtain ⟨hh, hd, hdx⟩ := orthFr_facts hfr
  have hHu : IsUnit Hm := (Matrix.isUnit_iff_isUnit_det Hm).2 hd.isUnit
  obtain ⟨v₀s, rfl⟩ : ∃ u : GlobalTheory.SmVec.smSub Hm σ, (u : H) = v₀ := ⟨⟨v₀, hsm⟩, rfl⟩
  have hI := fun (v v' : GlobalTheory.SmVec.smSub Hm σ) => GlobalTheory.T.complexifiedDerivedAction_isLieAction n Hm H σ hh hd hσ v.1 v'.1 v.2 v'.2
  have hc : ∀ Z (v : GlobalTheory.SmVec.smSub Hm σ), (dEnd hh hd hσ Z v : H) = dRepC Hm σ Z v :=
    fun Z v => dEnd_coe hh hd hσ Z v
  have hcomm : ∀ Z Z', dEnd hh hd hσ (Z * Z' - Z' * Z) =
      dEnd hh hd hσ Z * dEnd hh hd hσ Z' - dEnd hh hd hσ Z' * dEnd hh hd hσ Z := by
    intro Z Z'
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, hc]
    exact ((hI v v).1 1 Z Z').2.2
  have hxinv : x₀⁻¹ * x₀ = 1 := Matrix.nonsing_inv_mul x₀ hdx.isUnit
  have hxinv' : x₀ * x₀⁻¹ = 1 := Matrix.mul_nonsing_inv x₀ hdx.isUnit
  have hgl := glRel_opM (dEnd hh hd hσ) hcomm hxinv
  have hEv : ∀ a c, (opM (dEnd hh hd hσ) x₀ x₀⁻¹ a c v₀s : H) =
      dRepC Hm σ (x₀ * Matrix.single a c 1 * x₀⁻¹) v₀s := by
    intro a c; simp only [opM, Matrix.of_apply, hc]
  have hup : ∀ a c, a < c → opM (dEnd hh hd hσ) x₀ x₀⁻¹ a c v₀s = 0 := by
    intro a c hac
    apply Subtype.ext
    rw [hEv, hw a c hac.le, if_neg hac.ne, Submodule.coe_zero]
  have hdiag : ∀ a, opM (dEnd hh hd hσ) x₀ x₀⁻¹ a a v₀s = ((w a : ℂ)) • v₀s := by
    intro a
    apply Subtype.ext
    rw [hEv, hw a a le_rfl, if_pos rfl, Submodule.coe_smul]
  have htr := GlobalTheory.Mem.GelfCheck.trace_pow_apply (μ := fun a => (w a : ℂ)) hgl hdiag hup (k + 1)
  rw [trace_opM_pow _ hxinv'] at htr
  set c := GlobalTheory.Mem.Gelf.gelfC (fun a => (w a : ℂ)) (k + 1) with hcdef
  have hTv₀ : ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace v₀s : H) = c • (v₀s : H) := by
    rw [htr, Submodule.coe_smul]
  have hadj : ∀ u u' : GlobalTheory.SmVec.smSub Hm σ,
      ⟪((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace u : H), (u' : H)⟫_ℂ =
        ⟪(u : H), ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace u' : H)⟫_ℂ := by
    have hF : ∀ a b (v v' : GlobalTheory.SmVec.smSub Hm σ), ⟪(opM (dEnd hh hd hσ) 1 1 a b v : H), (v' : H)⟫_ℂ =
        ⟪(v : H), (opM (dEnd hh hd hσ) Hm⁻¹ Hm b a v' : H)⟫_ℂ := by
      intro a b v v'
      have hst : (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a 1 := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
        by_cases h1 : a = j <;> by_cases h2 : b = i <;> simp [h1, h2]
      have hcj : conjH Hm (Matrix.single a b 1) = (-1 : ℂ) • (Hm⁻¹ * Matrix.single b a 1 * Hm) := by
        rw [conjH, hst, neg_one_smul]
      simp only [opM, Matrix.of_apply, one_mul, mul_one]
      rw [hc, (hI v v').2.2.2, ← hc, hcj, map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
      ring
    intro u u'
    conv_rhs => rw [← trace_opM_pow (dEnd hh hd hσ) (Matrix.nonsing_inv_mul Hm hd.isUnit) (k + 1)]
    simp only [Matrix.trace, Matrix.diag, LinearMap.sum_apply, Submodule.coe_sum, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun a _ => pow_adjoint hF (k + 1) a a u u'
  have hint : ∀ g ∈ Formalism.QuantumDeterminants.UH Hm, ∀ (u : GlobalTheory.SmVec.smSub Hm σ) (hu : σ g (u : H) ∈ GlobalTheory.SmVec.smSub Hm σ),
      σ g ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace u : H) =
        ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace ⟨σ g u, hu⟩ : H) := by
    intro g hg u hu
    have hgu : IsUnit g := GlobalTheory.SmVec.isUnit_of_mem_UH hHu hg
    have hmem : ∀ x ∈ GlobalTheory.SmVec.smSub Hm σ, (σ g : H →ₗ[ℂ] H) x ∈ GlobalTheory.SmVec.smSub Hm σ :=
      fun x hx => GlobalTheory.SmVec.rep_mem hHu hσ hx hg
    let Tg : Module.End ℂ (GlobalTheory.SmVec.smSub Hm σ) := (σ g : H →ₗ[ℂ] H).restrict hmem
    have hTg : ∀ v, (Tg v : H) = σ g (v : H) := fun v => rfl
    have hE : ∀ a b, Tg * opM (dEnd hh hd hσ) 1 1 a b = opM (dEnd hh hd hσ) g g⁻¹ a b * Tg := by
      intro a b
      refine LinearMap.ext fun v => Subtype.ext ?_
      simp only [Module.End.mul_apply, opM, Matrix.of_apply, one_mul, mul_one, hTg, hc]
      exact (hI v v).2.2.1 g hg (Matrix.single a b 1)
    have hT : Tg * (opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace =
        (opM (dEnd hh hd hσ) g g⁻¹ ^ (k + 1)).trace * Tg := by
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul, pow_intertwine hE]
    rw [trace_opM_pow _ (Matrix.mul_nonsing_inv g ((Matrix.isUnit_iff_isUnit_det g).1 hgu))] at hT
    calc σ g ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace u : H)
        = ((Tg * (opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace) u : H) := rfl
      _ = (((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace * Tg) u : H) := by rw [hT]
      _ = ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace ⟨σ g u, hu⟩ : H) := rfl
  refine ⟨(starRingEnd ℂ) c, fun v hv => ?_⟩
  have hvs : v ∈ GlobalTheory.SmVec.smSub Hm σ := hv
  rw [← sub_eq_zero]
  apply eq_zero_of_inner_orbit hd hσ hi hv₀
  intro g hg
  have hgs : σ g (v₀s : H) ∈ GlobalTheory.SmVec.smSub Hm σ := GlobalTheory.SmVec.rep_mem hHu hσ v₀s.2 hg
  have e1 : gelfRep Hm σ k v = ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace ⟨v, hvs⟩ : H) :=
    gelfRep_eq hh hd hσ k ⟨v, hvs⟩
  have e2 : ⟪((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace ⟨v, hvs⟩ : H), σ g (v₀s : H)⟫_ℂ =
      ⟪v, ((opM (dEnd hh hd hσ) 1 1 ^ (k + 1)).trace ⟨σ g v₀s, hgs⟩ : H)⟫_ℂ :=
    hadj ⟨v, hvs⟩ ⟨σ g v₀s, hgs⟩
  have e3 := hint g hg v₀s hgs
  rw [inner_sub_left, e1, e2, ← e3, hTv₀, map_smul, inner_smul_right, inner_smul_left, Complex.conj_conj, sub_self]
end GlobalTheory.HolDict.GelfScalar
