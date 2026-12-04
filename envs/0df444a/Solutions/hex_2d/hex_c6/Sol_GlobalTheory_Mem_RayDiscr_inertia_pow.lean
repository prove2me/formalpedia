-- Prove2me | solution 1 for GlobalTheory.Mem.RayDiscr.inertia_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:42:34.978494+00:00
-- url     : https://prove2.me/submissions/158694c1-4ca9-4241-8ee1-730267aa5fd7

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipal
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Theorems.hex_be.hex_6c.Thm_GlobalTheory_Mem_RayDiscr_exists_ideal
import Theorems.hex_87.hex_73.Thm_GlobalTheory_Mem_RayDiscr_pow_absNorm_sub_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_FieldSize_RayDegree_exists_ideal
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_Mem_Fld_RayExp_heckeIdeal_pow
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_exists_ideal
import Theorems.hex_96.hex_99.Thm_GlobalTheory_Published_nonempty_algHom_of_isRay_of_dvd
import Theorems.hex_bb.hex_0f.Thm_GlobalTheory_RayMaximal_eq_of_forall_char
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayDiscr
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.Mem.RayDiscr
theorem _root_.solution (hR : RayField) (𝔭 : HeightOneSpectrum (𝓞 K)) {𝔪 : Ideal (𝓞 K)} (hm : 𝔪 ≠ ⊥)
    (hp : ¬ 𝔭.asIdeal ∣ 𝔪) (h : IsRayField K L (𝔭.asIdeal * 𝔪)) {σ : L ≃ₐ[K] L} (hσ : InInertia L 𝔭 σ) :
    σ ^ (Ideal.absNorm 𝔭.asIdeal - 1) = 1 := by
  obtain ⟨L', _, _, _, _, h'⟩ := hR K 𝔪 hm
  have := h.1
  obtain ⟨f⟩ := nonempty_algHom_of_isRay_of_dvd (L := L) (L' := L') (mul_ne_zero 𝔭.ne_bot hm) (dvd_mul_left 𝔪 _) h.2 h'
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower K L' L := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  obtain ⟨I, hI, hc, h1, h2⟩ := exists_ideal (L' := L') h σ
  have hres : AlgEquiv.restrictNormalHom L' σ = 1 := by
    obtain ⟨P, hP, hPo, hx⟩ := hσ
    refine h'.1 𝔭 hp _ ⟨P.under (𝓞 L'), inferInstance, inferInstance, fun x => ?_⟩
    have h1 : algebraMap (𝓞 L') (𝓞 L) (AlgEquiv.restrictNormalHom L' σ • x) = σ • algebraMap (𝓞 L') (𝓞 L) x :=
      RingOfIntegers.ext (σ.restrictNormal_commutes L' x)
    rw [Ideal.mem_under, map_sub, h1]
    exact hx _
  obtain ⟨α, β, ⟨-, hb, -, hb', hab, hpos⟩, e⟩ := (h'.2.2 I hI hc.of_mul_right_right).1 fun χ => by
    rw [h2, hres, map_one, Units.val_one]
  obtain ⟨x, rfl⟩ : β ∣ α := by
    rw [← Ideal.mem_span_singleton, ← Ideal.dvd_span_singleton, ← e]
    exact dvd_mul_left _ _
  have hb0 : Ideal.span {β} ≠ 0 := by simpa using hb
  obtain rfl : I = Ideal.span {x} := by
    rw [← Ideal.span_singleton_mul_span_singleton, mul_comm] at e
    exact mul_left_cancel₀ hb0 e
  have hx0 : x ≠ 0 := by simpa using hI
  have hx1 : x - 1 ∈ 𝔪 := by
    rw [← Ideal.dvd_span_singleton] at hab ⊢
    rw [show β * x - β = β * (x - 1) by ring, ← Ideal.span_singleton_mul_span_singleton] at hab
    exact hb'.symm.dvd_of_dvd_mul_left hab
  have hxp : x ∉ 𝔭.asIdeal := fun hx => 𝔭.prime.not_isUnit
    (hc.of_mul_right_left.isUnit_of_dvd' (Ideal.dvd_span_singleton.2 hx) dvd_rfl)
  have hcp : IsCoprime 𝔭.asIdeal 𝔪 := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have := 𝔭.isMaximal.eq_of_le hne le_sup_left
    exact hp (Ideal.dvd_iff_le.2 (this ▸ le_sup_right))
  set n := Ideal.absNorm 𝔭.asIdeal - 1
  have h3 := (h.2.2.2 (Ideal.span {x} ^ n) (pow_ne_zero _ hI) hc.pow_left).2 ⟨x ^ n, 1, ⟨pow_ne_zero _ hx0,
    one_ne_zero, by rw [← Ideal.span_singleton_pow]; exact hc.pow_left,
    by rw [Ideal.span_singleton_one, ← Ideal.one_eq_top]; exact isCoprime_one_left, ?_, fun φ => ?_⟩,
    by rw [Ideal.span_singleton_one, Ideal.mul_top, Ideal.span_singleton_pow]⟩
  · refine GlobalTheory.RayMaximal.eq_of_forall_char fun χ => Units.ext ?_
    rw [map_pow, Units.val_pow_eq_pow_val, ← h1, ← RayExp.heckeIdeal_pow L χ hI, h3, map_one, Units.val_one]
  · rw [← Ideal.dvd_span_singleton]
    refine hcp.mul_dvd (Ideal.dvd_span_singleton.2 (pow_absNorm_sub_one 𝔭 hxp)) (Ideal.dvd_span_singleton.2 ?_)
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one x n
    rw [hc]
    exact 𝔪.mul_mem_right _ hx1
  · have h4 := hpos φ
    have h5 : φ ((β * x : 𝓞 K) : K) * φ β = φ x * (φ β * φ β) := by
      rw [show ((β * x : 𝓞 K) : K) = (β : K) * (x : K) from rfl, map_mul]; ring
    rw [h5] at h4
    have h6 : 0 < φ x := by nlinarith [mul_self_nonneg (φ β)]
    simpa using pow_pos h6 n
end GlobalTheory.Mem.RayDiscr
