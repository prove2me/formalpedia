-- Prove2me | solution 1 for UpperTheory.exists_irreducible_subrep_hecke_eigen_of_invariant_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:28:47.662633+00:00
-- url     : https://prove2.me/submissions/5e48ae83-8c2a-44d5-892c-35281a72eec2

import Mathlib
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubrepFixedOfUnitary
import Definitions.hex_4d.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsIrreducibleSubrepHeckeEigenOfInvariantForm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_df.Thm_GlobalTheory_UnitaryContainsType_restr_apply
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.UnitaryContainsType.restr_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
namespace UpperTheory
theorem _root_.solution :
    ∀ (H W : Type) [Group H] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ H W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ),
        (∀ v, B v v = 0 → v = 0) → (∀ g u v, B (ρ g u) (ρ g v) = B u v) →
        (∀ v, ∃ K : Subgroup H, (∀ k ∈ K, ρ k v = v) ∧ FiniteDimensional ℂ (GlobalTheory.PRep.fixed ρ K) ∧ ∀ w, (Set.range fun k : K => ρ k w).Finite) →
        ∀ x : W, x ≠ 0 → ∃ U : Submodule ℂ W, (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ (∀ N ≤ U, (∀ g, ∀ u ∈ N, ρ g u ∈ N) → N = ⊥ ∨ N = U) ∧
          ∃ f ∈ U, f ≠ 0 ∧ ∀ (κ : Type) (s : Finset κ) (y : κ → H) (c : ℂ), ∑ i ∈ s, ρ (y i) x = c • x → ∑ i ∈ s, ρ (y i) f = c • f := by
  intro H W _ _ _ ρ B hB hinv hadm x hx
  classical
  obtain ⟨K, hKx, hfin, horb⟩ := hadm x
  set V := GlobalTheory.PRep.fixed ρ K with hVdef
  have memV : ∀ v, v ∈ V ↔ ∀ k ∈ K, ρ k v = v := by
    intro v
    change (∀ h : K, ρ h v = ((1 : K →* ℂˣ) h : ℂ) • v) ↔ _
    constructor
    · intro h k hk
      simpa using h ⟨k, hk⟩
    · intro h k
      simpa using h k k.2
  have hmul : ∀ a b : H, ∀ w, ρ a (ρ b w) = ρ (a * b) w := by
    intro a b w
    rw [map_mul, Module.End.mul_apply]
  have hinvc : ∀ a : H, ∀ w, ρ a⁻¹ (ρ a w) = w := by
    intro a w
    rw [hmul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hinvc' : ∀ a : H, ∀ w, ρ a (ρ a⁻¹ w) = w := by
    intro a w
    rw [hmul, mul_inv_cancel, map_one, Module.End.one_apply]
  have invB : ∀ g u v, B (ρ g u) v = B u (ρ g⁻¹ v) := by
    intro g u v
    rw [← hinv g⁻¹ (ρ g u) v, hinvc]
  have hxV : x ∈ V := (memV x).2 hKx
  have avg : ∀ u, ∃ u', u' ∈ V ∧ (∀ M : Submodule ℂ W, (∀ g, ∀ w ∈ M, ρ g w ∈ M) → u ∈ M → u' ∈ M) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ y ∈ V, B u' y = n * B u y ∧ B y u' = n * B y u := by
    intro u
    have hO := horb u
    refine ⟨∑ w ∈ hO.toFinset, w, ?_, ?_, hO.toFinset.card, ?_, ?_⟩
    · rw [memV]
      intro k hk
      rw [map_sum]
      apply Finset.sum_nbij' (fun w => ρ k w) (fun w => ρ k⁻¹ w)
      · intro w hw
        simp only [Set.Finite.mem_toFinset, Set.mem_range] at hw ⊢
        obtain ⟨k', rfl⟩ := hw
        exact ⟨⟨k, hk⟩ * k', by rw [hmul]; rfl⟩
      · intro w hw
        simp only [Set.Finite.mem_toFinset, Set.mem_range] at hw ⊢
        obtain ⟨k', rfl⟩ := hw
        exact ⟨⟨k, hk⟩⁻¹ * k', by rw [hmul]; rfl⟩
      · intro w _
        exact hinvc k w
      · intro w _
        exact hinvc' k w
      · intro w _
        rfl
    · intro M hM hu
      apply Submodule.sum_mem
      intro w hw
      simp only [Set.Finite.mem_toFinset, Set.mem_range] at hw
      obtain ⟨k', rfl⟩ := hw
      exact hM _ _ hu
    · exact Finset.card_pos.2 ⟨u, by simp only [Set.Finite.mem_toFinset, Set.mem_range]; exact ⟨1, by simp⟩⟩
    · intro y hy
      rw [memV] at hy
      have e1 : ∀ w ∈ hO.toFinset, B w y = B u y := by
        intro w hw
        simp only [Set.Finite.mem_toFinset, Set.mem_range] at hw
        obtain ⟨k', rfl⟩ := hw
        calc B (ρ k' u) y = B (ρ k' u) (ρ k' y) := by rw [hy k' k'.2]
          _ = B u y := hinv _ _ _
      have e2 : ∀ w ∈ hO.toFinset, B y w = B y u := by
        intro w hw
        simp only [Set.Finite.mem_toFinset, Set.mem_range] at hw
        obtain ⟨k', rfl⟩ := hw
        calc B y (ρ k' u) = B (ρ k' y) (ρ k' u) := by rw [hy k' k'.2]
          _ = B y u := hinv _ _ _
      constructor
      · rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul]
      · rw [map_sum, Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]
  have proj : ∀ S1 : Submodule ℂ W, FiniteDimensional ℂ S1 → ∀ v, ∃ p ∈ S1, ∀ s ∈ S1, B s (v - p) = 0 := by
    intro S1 hS1 v
    let b := Module.finBasis ℂ S1
    have ext0 : ∀ w, (∀ i, B (b i : W) w = 0) → ∀ s ∈ S1, B s w = 0 := by
      intro w hw s hs
      have h := b.ext (f₁ := (B.flip w).comp S1.subtype) (f₂ := 0) (fun i => by simpa using hw i)
      simpa using LinearMap.congr_fun h ⟨s, hs⟩
    let Φ : S1 →ₗ[ℂ] (Fin (Module.finrank ℂ S1) → ℂ) := LinearMap.pi (fun i => (B (b i : W)).comp S1.subtype)
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have h0 : ∀ i, B (b i : W) p = 0 := fun i => by simpa [Φ] using congr_fun hp i
      have := ext0 p h0 p p.2
      exact Subtype.ext (by simpa using hB _ this)
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
    obtain ⟨p, hp⟩ := hsurj (fun i => B (b i : W) v)
    refine ⟨p, p.2, ext0 _ ?_⟩
    intro i
    have := congr_fun hp i
    simp only [Φ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [map_sub, this, sub_self]
  let orth : Submodule ℂ W → Submodule ℂ W := fun M => ⨅ u : M, LinearMap.ker (B (u : W))
  have mem_orth : ∀ M w, w ∈ orth M ↔ ∀ u ∈ M, B u w = 0 := by
    intro M w
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  have orth_inv : ∀ M : Submodule ℂ W, (∀ g, ∀ u ∈ M, ρ g u ∈ M) → ∀ g, ∀ w ∈ orth M, ρ g w ∈ orth M := by
    intro M hM g w hw
    rw [mem_orth] at hw ⊢
    intro u hu
    have := hw _ (hM g⁻¹ u hu)
    rw [← hinv g (ρ g⁻¹ u) w, hinvc'] at this
    exact this
  have hBx : B x x ≠ 0 := fun h => hx (hB x h)
  have hex : ∃ d, ∃ N : Submodule ℂ W, (∀ g, ∀ u ∈ N, ρ g u ∈ N) ∧ (∃ u ∈ N, B u x ≠ 0) ∧
      Module.finrank ℂ ↥(N ⊓ V) = d :=
    ⟨_, ⊤, fun _ _ _ => Submodule.mem_top, ⟨x, Submodule.mem_top, hBx⟩, rfl⟩
  obtain ⟨N0, hN0i, ⟨u0, hu0N, hu0x⟩, hN0d⟩ := Nat.find_spec hex
  have hmin : ∀ N : Submodule ℂ W, (∀ g, ∀ u ∈ N, ρ g u ∈ N) → (∃ u ∈ N, B u x ≠ 0) →
      Nat.find hex ≤ Module.finrank ℂ ↥(N ⊓ V) :=
    fun N h1 h2 => Nat.find_min' hex ⟨N, h1, h2, rfl⟩
  haveI hfinV : FiniteDimensional ℂ V := hfin
  have finInf : ∀ N : Submodule ℂ W, FiniteDimensional ℂ ↥(N ⊓ V) :=
    fun N => Submodule.finiteDimensional_of_le inf_le_right
  let U : Submodule ℂ W := Submodule.span ℂ {w | ∃ h : H, ∃ s ∈ N0 ⊓ V, w = ρ h s}
  have hUi : ∀ g, ∀ u ∈ U, ρ g u ∈ U := by
    intro g u hu
    have : U ≤ U.comap (ρ g) := by
      rw [Submodule.span_le]
      rintro w ⟨h, s, hs, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hmul]
      exact Submodule.subset_span ⟨g * h, s, hs, rfl⟩
    exact this hu
  have hSU : N0 ⊓ V ≤ U := fun s hs => Submodule.subset_span ⟨1, s, hs, by simp⟩
  have hUN : U ≤ N0 := by
    rw [Submodule.span_le]
    rintro w ⟨h, s, hs, rfl⟩
    exact hN0i h s (Submodule.mem_inf.1 hs).1
  have hUV : U ⊓ V = N0 ⊓ V := le_antisymm (inf_le_inf_right _ hUN) (le_inf hSU inf_le_right)
  obtain ⟨s0, hs0V, hs0M, n0, hn0, hs0B⟩ := avg u0
  have hs0S : s0 ∈ N0 ⊓ V := Submodule.mem_inf.2 ⟨hs0M N0 hN0i hu0N, hs0V⟩
  have hs0x : B s0 x ≠ 0 := by
    rw [(hs0B x hxV).1]
    exact mul_ne_zero (by exact_mod_cast hn0.ne') hu0x
  have hirr : ∀ N ≤ U, (∀ g, ∀ u ∈ N, ρ g u ∈ N) → N = ⊥ ∨ N = U := by
    intro N hNU hNi
    by_cases hF : ∃ u ∈ N, B u x ≠ 0
    · right
      have h1 := hmin N hNi hF
      have hle : N ⊓ V ≤ N0 ⊓ V := by rw [← hUV]; exact inf_le_inf_right _ hNU
      haveI := finInf N0
      have heq : N ⊓ V = N0 ⊓ V := Submodule.eq_of_le_of_finrank_le hle (by rw [hN0d]; exact h1)
      apply le_antisymm hNU
      rw [Submodule.span_le]
      rintro w ⟨h, s, hs, rfl⟩
      have : s ∈ N ⊓ V := by rw [heq]; exact hs
      exact hNi h s (Submodule.mem_inf.1 this).1
    · left
      push_neg at hF
      have hS1 : N ⊓ V = ⊥ := by
        by_contra hne
        obtain ⟨s1, hs1, hs1ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        haveI := finInf N
        obtain ⟨p, hp, hpq⟩ := proj (N ⊓ V) inferInstance s0
        have hpS : p ∈ N0 ⊓ V := by rw [← hUV]; exact inf_le_inf_right _ hNU hp
        have hpN : p ∈ N := (Submodule.mem_inf.1 hp).1
        have hqx : B (s0 - p) x ≠ 0 := by
          rw [map_sub, LinearMap.sub_apply, hF p hpN, sub_zero]
          exact hs0x
        have hqV : s0 - p ∈ V := sub_mem hs0V (Submodule.mem_inf.1 hp).2
        have hqo : s0 - p ∈ orth N := by
          rw [mem_orth]
          intro n hn
          obtain ⟨n', hn'V, hn'M, m, hm, hnB⟩ := avg n
          have h1 := hpq n' (Submodule.mem_inf.2 ⟨hn'M N hNi hn, hn'V⟩)
          rw [(hnB _ hqV).1] at h1
          have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
          exact (mul_eq_zero.1 h1).resolve_left hm'
        have hqS : s0 - p ∈ N0 ⊓ V := sub_mem hs0S hpS
        have hlt : (U ⊓ orth N) ⊓ V < N0 ⊓ V := by
          refine lt_of_le_of_ne ?_ ?_
          · rw [← hUV]
            exact inf_le_inf_right _ inf_le_left
          · intro heq
            have hs1S : s1 ∈ N0 ⊓ V := by rw [← hUV]; exact inf_le_inf_right _ hNU hs1
            rw [← heq] at hs1S
            have ho := (mem_orth N s1).1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 hs1S).1).2 s1
              (Submodule.mem_inf.1 hs1).1
            exact hs1ne (hB _ ho)
        have hFN := hmin (U ⊓ orth N)
          (fun g u hu => Submodule.mem_inf.2 ⟨hUi g u (Submodule.mem_inf.1 hu).1,
            orth_inv N hNi g u (Submodule.mem_inf.1 hu).2⟩)
          ⟨s0 - p, Submodule.mem_inf.2 ⟨hSU hqS, hqo⟩, hqx⟩
        haveI := finInf N0
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      by_contra hv0
      have hvv : B v v ≠ 0 := fun h => hv0 (hB v h)
      have hex2 : ∃ h : H, ∃ s ∈ N0 ⊓ V, B (ρ h s) v ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hle : U ≤ LinearMap.ker (B.flip v) := by
          rw [Submodule.span_le]
          rintro w ⟨h, s, hs, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
          exact hall h s hs
        have := hle (hNU hv)
        simp only [LinearMap.mem_ker, LinearMap.flip_apply] at this
        exact hvv this
      obtain ⟨h, s, hs, hne⟩ := hex2
      rw [invB] at hne
      obtain ⟨v', hv'V, hv'M, m, hm, hvB⟩ := avg (ρ h⁻¹ v)
      have hv'N : v' ∈ N ⊓ V := Submodule.mem_inf.2 ⟨hv'M N hNi (hNi _ _ hv), hv'V⟩
      rw [hS1, Submodule.mem_bot] at hv'N
      have h2 := (hvB s (Submodule.mem_inf.1 hs).2).2
      rw [hv'N, map_zero] at h2
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      exact hne ((mul_eq_zero.1 h2.symm).resolve_left hm')
  haveI := finInf N0
  obtain ⟨p, hp, hpt⟩ := proj (N0 ⊓ V) inferInstance x
  have htU : x - p ∈ orth U := by
    rw [mem_orth]
    intro u hu
    obtain ⟨u', hu'V, hu'M, m, hm, huB⟩ := avg u
    have hu'S : u' ∈ N0 ⊓ V := by rw [← hUV]; exact Submodule.mem_inf.2 ⟨hu'M U hUi hu, hu'V⟩
    have htV : x - p ∈ V := sub_mem hxV (Submodule.mem_inf.1 hp).2
    have h1 := hpt u' hu'S
    rw [(huB _ htV).1] at h1
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact (mul_eq_zero.1 h1).resolve_left hm'
  refine ⟨U, hUi, hirr, p, hSU hp, ?_, ?_⟩
  · intro hp0
    rw [hp0, sub_zero] at htU
    exact hs0x ((mem_orth U x).1 htU s0 (hSU hs0S))
  · intro κ s y c hrel
    have hpU : p ∈ U := hSU hp
    have hr1 : ∑ i ∈ s, ρ (y i) p - c • p ∈ U :=
      Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => hUi _ _ hpU) (Submodule.smul_mem _ _ hpU)
    have hr2 : ∑ i ∈ s, ρ (y i) p - c • p ∈ orth U := by
      have e : ∑ i ∈ s, ρ (y i) p - c • p = -(∑ i ∈ s, ρ (y i) (x - p) - c • (x - p)) := by
        simp only [map_sub, Finset.sum_sub_distrib, smul_sub, hrel]
        abel
      rw [e]
      exact Submodule.neg_mem _ (Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ => orth_inv U hUi _ _ htU) (Submodule.smul_mem _ _ htU))
    have := (mem_orth U _).1 hr2 _ hr1
    exact sub_eq_zero.1 (hB _ this)
end UpperTheory
