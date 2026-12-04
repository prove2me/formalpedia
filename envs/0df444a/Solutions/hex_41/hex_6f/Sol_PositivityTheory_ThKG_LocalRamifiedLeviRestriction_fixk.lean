-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.fixk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:37.726466+00:00
-- url     : https://prove2.me/submissions/bb7c7758-0b58-439a-b257-84448c09c97e

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Theorems.hex_1c.hex_7c.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cs_mem
import Theorems.hex_d7.hex_73.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_exists_invar
import Theorems.hex_86.hex_56.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mem_of_cs
import Theorems.hex_b9.hex_6f.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cs_ne
import Theorems.hex_f0.hex_87.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_nhds_sub
import Theorems.hex_4d.hex_f9.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_open
import Theorems.hex_da.hex_5a.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_compact
import Theorems.hex_14.hex_70.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_small
import Theorems.hex_55.hex_9e.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_large
import Theorems.hex_32.hex_d4.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_mul
import Theorems.hex_d4.hex_0b.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_mono
import Theorems.hex_a0.hex_5e.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_mb_smul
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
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
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution [T2Space k] {Z : Submodule ℂ (Matrix m n k → ℂ)} {U₀ : Set (Matrix m n k)} (hU : Kil Z U₀) {X₀ : Matrix m n k}
    {P : Matrix m n k → Matrix m m k} {Q : Matrix m n k → Matrix n n k} (cP : ContinuousAt P X₀) (cQ : ContinuousAt Q X₀)
    (P₀ : P X₀ * P X₀ = P X₀) (Q₀ : Q X₀ * Q X₀ = Q X₀) {l : kˣ} (hl : valuation k (l : k) = 1) {c : ℂ} (hc : c ≠ 1)
    {B₀ : Set (Matrix m n k)} (hB : B₀ ∈ 𝓝 X₀)
    (h : ∀ X ∈ B₀, X ∈ U₀ ∨ (P X * P X = P X ∧ Q X * Q X = Q X ∧ P X * X = X * Q X ∧ ∀ Φ ∈ SB (Matrix m n k),
      (fun S : Matrix m n k => Φ (idp (P X) ((l⁻¹ : kˣ) - 1) * S * idp (Q X) (l - 1))) - c • Φ ∈ Z)) :
    ∃ B ∈ 𝓝 X₀, Kil Z B := by
  obtain ⟨a, ha, hPa⟩ := mb_large (P X₀)
  obtain ⟨b, hb, hQb⟩ := mb_large (Q X₀)
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  set e := (a * b)⁻¹ with he
  have e0 : e ≠ 0 := inv_ne_zero (mul_ne_zero a0 b0)
  have sm : ∀ c' : k, ∀ S ∈ mb m n (e * c'), S ∈ lam (P X₀) (Q X₀) c' := fun c' S hS => by
    have k1 : a * (e * c') * b = c' := by rw [he]; field_simp
    have k2 : valuation k (a * (e * c')) ≤ valuation k c' := by
      conv_rhs => rw [← k1, map_mul]
      exact le_mul_of_one_le_right' hb
    have k3 : valuation k (e * c' * b) ≤ valuation k c' := by
      conv_rhs => rw [← k1, mul_assoc, map_mul]
      exact le_mul_of_one_le_left' ha
    have k4 : valuation k (e * c') ≤ valuation k c' := le_trans (by rw [map_mul _ _ b]; exact le_mul_of_one_le_right' hb) k3
    exact ⟨mb_mono k4 hS, mb_mono k2 (mb_mul hPa hS), mb_mono k3 (mb_mul hS hQb), k1 ▸ mb_mul (mb_mul hPa hS) hQb⟩
  have lo : ∀ c' : k, c' ≠ 0 → IsOpen (lam (P X₀) (Q X₀) c' : Set (Matrix m n k)) := fun c' h0 =>
    AddSubgroup.isOpen_mono (H₁ := mb m n (e * c')) (sm c') (mb_open (mul_ne_zero e0 h0))
  have lc : ∀ c' : k, c' ≠ 0 → IsCompact (lam (P X₀) (Q X₀) c' : Set (Matrix m n k)) := fun c' h0 =>
    (mb_compact c').of_isClosed_subset (AddSubgroup.isClosed_of_isOpen _ (lo c' h0)) fun S hS => hS.1
  have sl : ∀ (c' x : k), valuation k x ≤ 1 → ∀ S ∈ lam (P X₀) (Q X₀) c', x • S ∈ lam (P X₀) (Q X₀) c' := fun c' x hx S hS => by
    refine ⟨mb_smul hx hS.1, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_smul, Matrix.smul_mul]
    exacts [mb_smul hx hS.2.1, mb_smul hx hS.2.2.1, mb_smul hx hS.2.2.2]
  have stL : ∀ (c' x : k) (P' : Matrix m m k), P' - P X₀ ∈ mb m m e → valuation k x ≤ 1 → ∀ S ∈ lam (P X₀) (Q X₀) c',
      idp P' x * S ∈ lam (P X₀) (Q X₀) c' := fun c' x P' hP hx S hS => by
    have : idp P' x * S = S + x • (P X₀ * S + (P' - P X₀) * S) := by
      simp [idp, Matrix.add_mul, Matrix.sub_mul]
    rw [this]
    refine add_mem hS (sl _ _ hx _ (add_mem ⟨hS.2.1, ?_, hS.2.2.2, ?_⟩ (sm _ _ (mb_mul hP hS.1))))
    · rw [← Matrix.mul_assoc, P₀]; exact hS.2.1
    · rw [← Matrix.mul_assoc, P₀]; exact hS.2.2.2
  have stR : ∀ (c' x : k) (Q' : Matrix n n k), Q' - Q X₀ ∈ mb n n e → valuation k x ≤ 1 → ∀ S ∈ lam (P X₀) (Q X₀) c',
      S * idp Q' x ∈ lam (P X₀) (Q X₀) c' := fun c' x Q' hQ hx S hS => by
    have : S * idp Q' x = S + x • (S * Q X₀ + S * (Q' - Q X₀)) := by
      simp [idp, Matrix.mul_add, Matrix.mul_sub]
    rw [this]
    refine add_mem hS (sl _ _ hx _ (add_mem ⟨hS.2.2.1, ?_, ?_, ?_⟩ (sm _ _ (mul_comm c' e ▸ mb_mul hS.1 hQ))))
    · rw [← Matrix.mul_assoc]; exact hS.2.2.2
    · rw [Matrix.mul_assoc, Q₀]; exact hS.2.2.1
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (Q X₀), Q₀]; exact hS.2.2.2
  have n1 : {X | P X - P X₀ ∈ mb m m e} ∈ 𝓝 X₀ :=
    (cP.sub continuousAt_const).preimage_mem_nhds ((mb_open e0).mem_nhds (by simp [zero_mem]))
  have n2 : {X | Q X - Q X₀ ∈ mb n n e} ∈ 𝓝 X₀ :=
    (cQ.sub continuousAt_const).preimage_mem_nhds ((mb_open e0).mem_nhds (by simp [zero_mem]))
  obtain ⟨r, r0, hr⟩ := mb_small (nhds_sub (inter_mem hB (inter_mem n1 n2)))
  refine ⟨{X | X - X₀ ∈ mb m n r}, ((mb_open r0).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp [zero_mem]),
    fun Φ hΦ hs => ?_⟩
  obtain ⟨W, hW, hi⟩ := exists_invar hΦ
  obtain ⟨c', c0, hc'⟩ := mb_small (inter_mem hW ((mb_open r0).mem_nhds (zero_mem _)))
  refine mem_of_cs (lo c' c0) hΦ (fun S hS => hi S (hc' hS.1).1) Z fun y hy => ?_
  have inB : ∀ X, X - y ∈ lam (P X₀) (Q X₀) c' → X ∈ B₀ ∩ ({X | P X - P X₀ ∈ mb m m e} ∩ {X | Q X - Q X₀ ∈ mb n n e}) := fun X hX => by
    have := hr (add_mem (hc' hX.1).2 (hs y hy))
    simpa using this
  by_cases hU' : ∀ X, X - y ∈ lam (P X₀) (Q X₀) c' → X ∈ U₀
  · exact hU _ (cs_mem (lo c' c0) (lc c' c0) y) fun X hX => hU' X (cs_ne hX)
  push Not at hU'
  obtain ⟨X, hX, hXU⟩ := hU'
  obtain ⟨hX0, hX1, hX2⟩ := inB X hX
  obtain ⟨p2, q2, pq, hop⟩ := (h X hX0).resolve_left hXU
  have v1 : valuation k ((l : k) - 1) ≤ 1 := (valuation k).map_sub_le hl.le (by simp)
  have v2 : valuation k (((l⁻¹ : kˣ) : k) - 1) ≤ 1 := (valuation k).map_sub_le (by simp [hl]) (by simp)
  have l0 : (l : k) ≠ 0 := l.ne_zero
  have iP : idp (P X) (l - 1) * idp (P X) ((l⁻¹ : kˣ) - 1) = 1 := by
    simp only [idp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, p2, smul_add, smul_smul,
      add_assoc, ← add_smul, Units.val_inv_eq_inv_val]
    rw [show (l : k) - 1 + (((l : k)⁻¹ - 1) + ((l : k)⁻¹ - 1) * (l - 1)) = 0 by field_simp; ring]; simp
  have iQ : idp (Q X) (l - 1) * idp (Q X) ((l⁻¹ : kˣ) - 1) = 1 := by
    simp only [idp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, q2, smul_add, smul_smul,
      add_assoc, ← add_smul, Units.val_inv_eq_inv_val]
    rw [show (l : k) - 1 + (((l : k)⁻¹ - 1) + ((l : k)⁻¹ - 1) * (l - 1)) = 0 by field_simp; ring]; simp
  have fx : idp (P X) ((l⁻¹ : kˣ) - 1) * X * idp (Q X) (l - 1) = X := by
    have : idp (P X) ((l⁻¹ : kˣ) - 1) * X = X * idp (Q X) ((l⁻¹ : kˣ) - 1) := by
      simp [idp, Matrix.mul_add, Matrix.add_mul, pq]
    rw [this, Matrix.mul_assoc, mul_eq_one_comm.1 iQ, Matrix.mul_one]
  have e1 : (fun S : Matrix m n k => cs (lam (P X₀) (Q X₀) c') y (idp (P X) ((l⁻¹ : kˣ) - 1) * S * idp (Q X) (l - 1))) =
      cs (lam (P X₀) (Q X₀) c') y := by
    funext S
    have d : idp (P X) ((l⁻¹ : kˣ) - 1) * S * idp (Q X) (l - 1) - X =
        idp (P X) ((l⁻¹ : kˣ) - 1) * (S - X) * idp (Q X) (l - 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, fx]
    have sh : ∀ T, T - y ∈ lam (P X₀) (Q X₀) c' ↔ T - X ∈ lam (P X₀) (Q X₀) c' := fun T =>
      ⟨fun hT => by simpa using sub_mem hT hX, fun hT => by simpa using add_mem hT hX⟩
    have : idp (P X) ((l⁻¹ : kˣ) - 1) * S * idp (Q X) (l - 1) - y ∈ lam (P X₀) (Q X₀) c' ↔
        S - y ∈ lam (P X₀) (Q X₀) c' := by
      rw [sh, sh, d]
      refine ⟨fun hT => ?_, fun hT => stR _ _ _ hX2 v1 _ (stL _ _ _ hX1 v2 _ hT)⟩
      have := stR _ _ _ hX2 v2 _ (stL _ _ _ hX1 v1 _ hT)
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, iP, Matrix.one_mul, Matrix.mul_assoc, iQ, Matrix.mul_one] at this
    classical
    simp only [cs, Set.indicator_apply, Set.mem_setOf_eq, this, Pi.one_apply]
  have := hop _ (cs_mem (lo c' c0) (lc c' c0) y)
  rw [e1] at this
  have h2 := Z.smul_mem (1 - c)⁻¹ this
  rwa [show cs (lam (P X₀) (Q X₀) c') y - c • cs (lam (P X₀) (Q X₀) c') y = (1 - c) • cs (lam (P X₀) (Q X₀) c') y by
    rw [sub_smul, one_smul], smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hc.symm), one_smul] at h2
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
