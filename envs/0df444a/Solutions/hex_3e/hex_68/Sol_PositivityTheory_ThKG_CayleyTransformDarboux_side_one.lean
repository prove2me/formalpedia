-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.side_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:30.812285+00:00
-- url     : https://prove2.me/submissions/02bdf1ed-e7e5-4766-8a31-d4d7bf97a2fe

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Theorems.hex_dc.hex_6b.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_poly_step
import Theorems.hex_ac.hex_15.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_aeval_int
import Theorems.hex_57.hex_a4.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_aeval_mem
import Theorems.hex_21.hex_3f.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_hD_pos
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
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
import Theorems.hex_2b.hex_77.Thm_P2M_PositivityTheory_KReal_genG_le__7406e1e366d6
import Theorems.hex_f2.hex_6a.Thm_P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
import Theorems.hex_bf.hex_cd.Thm_P2M_PositivityTheory_KReal_le_genG__33d9f57319d5
import Theorems.hex_98.hex_44.Thm_P2M_PositivityTheory_KReal_sameBlock_symm__985863349e6d
import Theorems.hex_85.hex_1c.Thm_PositivityTheory_KReal_casK_intertw
import Theorems.hex_ba.hex_3b.Thm_PositivityTheory_KReal_casK_mem
import Theorems.hex_06.hex_06.Thm_PositivityTheory_KReal_cas_bound_gl
import Theorems.hex_fb.hex_29.Thm_PositivityTheory_KReal_cas_cyc
import Theorems.hex_f3.hex_f0.Thm_PositivityTheory_KReal_cas_hw
import Theorems.hex_42.hex_b8.Thm_PositivityTheory_KReal_glK_of_lie
import Theorems.hex_37.hex_54.Thm_PositivityTheory_KReal_kSt_cycK
import Theorems.hex_85.hex_ec.Thm_PositivityTheory_KReal_sb_of_pos
import Theorems.hex_c1.hex_20.Thm_PositivityTheory_KReal_sb_refl
import Theorems.hex_a4.hex_4d.Thm_PositivityTheory_KReal_sb_trans
import Theorems.hex_1b.hex_aa.Thm_PositivityTheory_KReal_sb_tri
import Theorems.hex_6b.hex_22.Thm_PositivityTheory_KReal_self_mem_cycK
import Theorems.hex_23.hex_66.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_cyc_le
import Theorems.hex_b3.hex_49.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_dg_hw
import Theorems.hex_d7.hex_56.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_low_eig
import Theorems.hex_50.hex_42.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_low_map
import Theorems.hex_b4.hex_40.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_un_mem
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
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution {La : Ix r s → ℚ} {T : Type} [AddCommGroup T] [Module ℂ T] {act : Mat r s →ₗ[ℂ] Module.End ℂ T}
    (h : Side La T act) : ∃ f : T, HwK (units act) La f ∧ genG act (Submodule.span ℂ {f}) = ⊤ ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (act' : Mat r s →ₗ[ℂ] Module.End ℂ M), IsLie act' →
        ∀ (J : Type) [Fintype J] (φ : J → T →ₗ[ℂ] M) (x : J → T), (∀ i Y y, φ i (act Y y) = act' Y (φ i y)) →
          HwK (units act') La (∑ i, φ i (x i)) → ∃ c : J → ℂ, ∑ i, φ i (x i) = ∑ i, c i • φ i f := by
  classical
  obtain ⟨hL, hT, A, _, _, _, ρ, ι, f, hadj, hgl, hw, hι, hgen, hs⟩ := h
  have hwf : HwK (units act) La (ι f) :=
    ⟨fun a => by rw [units, ← hι a a (sb_refl a), hw.1, map_smul],
      fun a b e => by rw [units, ← hι a b (sb_of_pos e), hw.2 a b e, map_zero]⟩
  refine ⟨ι f, hwf, hgen, fun M _ _ act' hL' J _ φ x hφ hu => ?_⟩
  let V : Submodule ℂ A := cycK ρ f
  let ρV : Ix r s → Ix r s → Module.End ℂ V := fun a b =>
    if h : sameBlock a b then (ρ a b).restrict (kSt_cycK ρ f a b h) else 0
  have hρV : ∀ a b, sameBlock a b → ∀ v : V, ((ρV a b v : V) : A) = ρ a b v := by
    intro a b h v
    simp only [ρV, dif_pos h]
    rfl
  let ιV : V →ₗ[ℂ] T := ι ∘ₗ V.subtype
  have hιV : ∀ a b, sameBlock a b → ∀ v, ιV (ρV a b v) = act (Eab a b) (ιV v) := by
    intro a b h v
    change ι ((ρV a b v : V) : A) = act (Eab a b) (ι (v : A))
    rw [hρV a b h, hι a b h]
  have hadjV : AdjK ρV := by
    intro a b h u v
    rw [Submodule.coe_inner, Submodule.coe_inner, hρV a b h, hρV b a (sameBlock_symm' h)]
    exact hadj a b h _ _
  set c0 : ℝ := ((casW La : ℚ) : ℝ) with hc0
  have hcc : (c0 : ℂ) = ((casW La : ℚ) : ℂ) := by simp [hc0]
  have hcV : casK ρV = (c0 : ℂ) • (1 : Module.End ℂ V) := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have h1 := casK_intertw (ρ := ρV) (ρ' := ρ) V.subtype (fun a b h v => hρV a b h v) v
    change ((casK ρV v : V) : A) = (c0 : ℂ) • (v : A)
    rw [hcc, ← cas_cyc hgl hw v v.2]
    exact h1
  have hsV : StarK act (LinearMap.range ιV) c0 := by
    intro t ht x hx
    refine hs t ht x (Submodule.span_mono ?_ hx)
    rintro y ⟨a, b, hab, v, ⟨w, rfl⟩, rfl⟩
    exact ⟨a, b, hab, _, ⟨(w : A), rfl⟩, rfl⟩
  obtain ⟨hinj, hfin⟩ := cas_bound_gl act hL ρV hadjV c0 hcV ιV hιV hsV
  have hfV : f ∈ V := self_mem_cycK ρ f
  have hG : genG act (LinearMap.range ιV) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine genG_le' ?_ (genG_stable' _ _)
    rw [Submodule.span_singleton_le_iff_mem]
    exact le_genG' _ _ ⟨⟨f, hfV⟩, rfl⟩
  rw [hG] at hinj hfin
  have hVK : KSt (units act) (LinearMap.range ιV) := by
    rintro a b e _ ⟨v, rfl⟩
    exact ⟨_, hιV a b e v⟩
  have hp : ∀ i, ∃ p : ℂ[X], p.eval (c0 : ℂ) ≠ 0 ∧ aeval (casK (units act)) p (x i) ∈ LinearMap.range ιV := fun i => by
    obtain ⟨F, hF, hxF, hFK⟩ := hfin (x i) trivial
    have hCF : ∀ y ∈ F, casK (units act) y ∈ F := fun y hy => casK_mem hFK hy
    obtain ⟨p, hp1, hp2⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℂ ((casK (units act)).restrict hCF)
    refine poly_step _ _ _ (fun y => hinj y trivial) _ _ p rfl hp1.ne_zero ?_
    have := aeval_int (C := (casK (units act)).restrict hCF) (C' := casK (units act)) F.subtype (fun _ => rfl) p ⟨x i, hxF⟩
    rw [hp2] at this
    rw [show aeval (casK (units act)) p (x i) = _ from this.symm]
    simp
  choose p hp1 hp2 using hp
  have hP : ∀ i, aeval (casK (units act)) (∏ j, p j) (x i) ∈ LinearMap.range ιV := fun i => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, Module.End.mul_apply]
    exact aeval_mem (fun y hy => casK_mem hVK hy) _ (hp2 i)
  have hP0 : (∏ j, p j).eval (c0 : ℂ) ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hp1 j
  set u := ∑ i, φ i (x i) with hu0
  have hcu : casK (units act') u = (c0 : ℂ) • u := by rw [hcc]; exact cas_hw (glK_of_lie hL') hu
  have e1 : (∏ j, p j).eval (c0 : ℂ) • u = ∑ i, φ i (aeval (casK (units act)) (∏ j, p j) (x i)) := by
    rw [← Module.End.aeval_apply_of_mem_apply_eq_smul hcu, hu0, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (aeval_int (φ i) (casK_intertw (φ i) fun a b _ v => hφ i _ v) _ _).symm
  have hL1 : Lie (one act) := fun X Y => hL (X ()) (Y ())
  have hun : ∀ {N : Type} [AddCommGroup N] [Module ℂ N] (a' : Mat r s →ₗ[ℂ] Module.End ℂ N) (w : Unit) (a b : Ix r s),
      one a' (un w a b) = units a' a b := fun _ _ _ _ => rfl
  obtain ⟨W, hW1, hW2, hW3⟩ := cyc_le hL1 (sb := sameBlock) (pos := posC) (z := fun _ _ => False) (fun _ _ _ => sb_trans) sb_refl
    (fun _ _ => sb_of_pos) hD (fun _ _ e => (hD_pos e).le) (fun _ _ e => e.elim)
    (fun a b e e' => Or.inl ((sb_tri e).imp_right fun x => x.resolve_right fun y => (hD_pos y).not_ge e'))
    (Λ := fun _ a => (La a : ℂ)) (f := ι f) (fun _ a => hwf.1 a) (fun _ a b e => hwf.2 a b e)
    (Submodule.mem_span_singleton_self _) (fun _ _ _ e => e.elim)
  have hVW : LinearMap.range ιV ≤ W := by
    rintro _ ⟨v, rfl⟩
    have : V ≤ W.comap ι := sInf_le ⟨hW1, fun a b e y hy => by
      rw [Submodule.mem_comap, hι a b e]; exact hW3 _ (un_mem () e) _ hy⟩
    exact this v.2
  have hd := fun i => Submodule.mem_sup.1 (hW2 (hVW (hP i)))
  choose y hy z hz hyz using hd
  choose c hc using fun i => Submodule.mem_span_singleton.1 (hy i)
  set lam : ℂ := ∑ _w : Unit, ∑ a, hD a * (La a : ℂ)
  have e2 : (∏ j, p j).eval (c0 : ℂ) • u - ∑ i, c i • φ i (ι f) = ∑ i, φ i (z i) := by
    rw [e1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← hyz i, ← hc i, map_add, map_smul, add_sub_cancel_left]
  have e3 : ∑ i, φ i (z i) = 0 := by
    refine low_eig (T := one act' (dg Unit hD)) (lam := lam)
      (Submodule.sum_mem _ fun i _ => low_map (φ i) (fun v => hφ i _ v) (hz i)) ?_
    rw [← e2]
    refine sub_mem (Submodule.smul_mem _ _ (dg_hw (act := one act') hD (Λ := fun _ a => (La a : ℂ)) fun _ a => hu.1 a))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (dg_hw (act := one act') hD (Λ := fun _ a => (La a : ℂ)) fun _ a => ?_))
    change act' (Eab a a) _ = _
    rw [← hφ, show act (Eab a a) (ι f) = _ from hwf.1 a, map_smul]
  rw [e3, sub_eq_zero] at e2
  refine ⟨fun i => ((∏ j, p j).eval (c0 : ℂ))⁻¹ * c i, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => mul_smul _ (c i) (φ i (ι f)), ← Finset.smul_sum, ← e2, inv_smul_smul₀ hP0]
end PositivityTheory.ThKG.CayleyTransformDarboux
