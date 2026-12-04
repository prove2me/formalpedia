-- Prove2me | solution 1 for PositivityTheory.Sph.count_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:16:44.038707+00:00
-- url     : https://prove2.me/submissions/716a3f4b-8460-4258-8310-19620c14b06e

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_b0.hex_5b.Thm_PositivityTheory_Sph_ncard_orb
import Theorems.hex_c0.hex_f2.Thm_PositivityTheory_Sph_orb_mul
import Theorems.hex_69.hex_67.Thm_PositivityTheory_Sph_orb_symm
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]
namespace PositivityTheory.Sph
theorem _root_.solution {U P K : Subgroup G} (hPU : P ≤ U) {f f' : G → ℂ} (f1 : f 1 = 1) (f1' : f' 1 = 1)
    (hf : ∀ p ∈ P, ∀ g ∈ U, ∀ k ∈ K, f (p * g * k) = f p * f g)
    (hf' : ∀ p ∈ P, ∀ g ∈ U, ∀ k ∈ K, f' (p * g * k) = f' p * f' g)
    (hmod : ∀ p ∈ P, f p * f' p * (((P ⊓ K).map (MulAut.conj p).toMonoidHom).relIndex (P ⊓ K) : ℂ) =
      (((P ⊓ K).map (MulAut.conj p⁻¹).toMonoidHom).relIndex (P ⊓ K) : ℂ))
    {A B : Set (G ⧸ (P ⊓ K))} (hA : A.Finite) (hB : B.Finite)
    (hBP : ∀ e ∈ B, Quotient.out e ∈ P)
    (hAB : ∀ d ∈ A, orb (P ⊓ K) (Quotient.out d)⁻¹ ⊆ B) (hBA : ∀ e ∈ B, orb (P ⊓ K) (Quotient.out e)⁻¹ ⊆ A) :
    ∑ᶠ d ∈ A, f' (Quotient.out d) = ∑ᶠ e ∈ B, f (Quotient.out e) := by
  classical
  have bi' : ∀ a ∈ P ⊓ K, ∀ g ∈ U, ∀ b ∈ P ⊓ K, f' (a * g * b) = f' g := fun a ha g hg b hb => by
    rw [hf' a ha.1 g hg b hb.2]
    have : f' a = 1 := by simpa [f1'] using hf' 1 P.one_mem 1 U.one_mem a ha.2
    rw [this, one_mul]
  have finv : ∀ p ∈ P, f p * f p⁻¹ = 1 := fun p hp => by
    have := hf p hp p⁻¹ (hPU (P.inv_mem hp)) 1 K.one_mem
    rwa [mul_one, mul_inv_cancel, f1, eq_comm] at this
  have hN : ∀ y : G, (orb (P ⊓ K) y).Finite → ((orb (P ⊓ K) y).ncard : ℂ) ≠ 0 := fun y hy =>
    Nat.cast_ne_zero.2 ((Set.ncard_pos hy).2 ⟨_, 1, (P ⊓ K).one_mem, rfl⟩).ne'
  have finA : ∀ d ∈ A, (orb (P ⊓ K) (Quotient.out d)⁻¹).Finite := fun d hd => hB.subset (hAB d hd)
  have finB : ∀ e ∈ B, (orb (P ⊓ K) (Quotient.out e)).Finite := fun e he => by
    have hd : (((Quotient.out e)⁻¹ : G) : G ⧸ (P ⊓ K)) ∈ A := hBA e he ⟨1, (P ⊓ K).one_mem, by rw [one_mul]⟩
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (P ⊓ K) (Quotient.out e)⁻¹
    have h2 := finA _ hd
    rwa [hm, mul_inv_rev, inv_inv, show ((m : G))⁻¹ * Quotient.out e = ((m : G))⁻¹ * Quotient.out e * 1 by rw [mul_one],
      orb_mul ((P ⊓ K).inv_mem m.2) (P ⊓ K).one_mem] at h2
  let w : G ⧸ (P ⊓ K) → ℂ := fun d => f' (Quotient.out d) / ((orb (P ⊓ K) (Quotient.out d)⁻¹).ncard : ℂ)
  have s1 : ∀ d ∈ A, f' (Quotient.out d) =
      ∑ e ∈ hB.toFinset, if e ∈ orb (P ⊓ K) (Quotient.out d)⁻¹ then w d else 0 := fun d hd => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e : ((hB.toFinset.filter (· ∈ orb (P ⊓ K) (Quotient.out d)⁻¹) : Finset (G ⧸ (P ⊓ K))) : Set (G ⧸ (P ⊓ K))) =
        orb (P ⊓ K) (Quotient.out d)⁻¹ := by
      ext c
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hAB d hd h, h⟩⟩
    rw [← Set.ncard_coe_finset, e]
    simp only [w]
    field_simp [hN _ (finA d hd)]
  have s2 : ∀ e ∈ B, (∑ d ∈ hA.toFinset, if e ∈ orb (P ⊓ K) (Quotient.out d)⁻¹ then w d else 0) = f (Quotient.out e) :=
    fun e he => by
    have hr : (Quotient.out e)⁻¹ ∈ P := P.inv_mem (hBP e he)
    have hcond : ∀ d ∈ hA.toFinset, (if e ∈ orb (P ⊓ K) (Quotient.out d)⁻¹ then w d else 0) =
        if d ∈ orb (P ⊓ K) (Quotient.out e)⁻¹ then f' (Quotient.out e)⁻¹ / ((orb (P ⊓ K) (Quotient.out e)).ncard : ℂ) else 0 :=
      fun d _ => by
      by_cases h1 : e ∈ orb (P ⊓ K) (Quotient.out d)⁻¹
      · have h2 := orb_symm (P ⊓ K) h1
        rw [if_pos h1, if_pos h2]
        obtain ⟨a, ha, hd'⟩ := h2
        obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (P ⊓ K) (a * (Quotient.out e)⁻¹)
        have hod : Quotient.out d = a * (Quotient.out e)⁻¹ * m := by rw [hd', hm]
        simp only [w]
        rw [hod, bi' a ha _ (hPU hr) m m.2, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc,
          orb_mul ((P ⊓ K).inv_mem m.2) ((P ⊓ K).inv_mem ha)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (orb_symm (P ⊓ K) h2))]
    rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e1 : ((hA.toFinset.filter (· ∈ orb (P ⊓ K) (Quotient.out e)⁻¹) : Finset (G ⧸ (P ⊓ K))) : Set (G ⧸ (P ⊓ K))) =
        orb (P ⊓ K) (Quotient.out e)⁻¹ := by
      ext c
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hBA e he h, h⟩⟩
    rw [← Set.ncard_coe_finset, e1, ncard_orb, ncard_orb]
    have hm := hmod _ hr
    rw [inv_inv] at hm
    have hn2 : ((((P ⊓ K).map (MulAut.conj (Quotient.out e)).toMonoidHom).relIndex (P ⊓ K) : ℕ) : ℂ) ≠ 0 := by
      rw [← ncard_orb]; exact hN _ (finB e he)
    have hfr := finv _ hr
    rw [inv_inv] at hfr
    rw [eq_comm, ← mul_div_assoc, eq_div_iff hn2, ← hm]
    linear_combination ((((((P ⊓ K).map (MulAut.conj (Quotient.out e)⁻¹).toMonoidHom).relIndex (P ⊓ K) : ℕ) : ℂ)) *
      f' (Quotient.out e)⁻¹) * hfr
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB]
  calc ∑ d ∈ hA.toFinset, f' (Quotient.out d)
      = ∑ d ∈ hA.toFinset, ∑ e ∈ hB.toFinset, (if e ∈ orb (P ⊓ K) (Quotient.out d)⁻¹ then w d else 0) :=
        Finset.sum_congr rfl fun d hd => s1 d (hA.mem_toFinset.1 hd)
    _ = ∑ e ∈ hB.toFinset, ∑ d ∈ hA.toFinset, (if e ∈ orb (P ⊓ K) (Quotient.out d)⁻¹ then w d else 0) := Finset.sum_comm
    _ = ∑ e ∈ hB.toFinset, f (Quotient.out e) := Finset.sum_congr rfl fun e he => s2 e (hB.mem_toFinset.1 he)
end PositivityTheory.Sph
