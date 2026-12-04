-- Prove2me | solution 1 for PositivityTheory.RL.Up.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:22:26.483315+00:00
-- url     : https://prove2.me/submissions/4bc082be-55d6-4e20-b405-ecc40c17e1f4

import Mathlib
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_41.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Theorems.hex_2a.hex_4e.Thm_PositivityTheory_RL_Up_exists_ne
import Theorems.hex_95.hex_07.Thm_PositivityTheory_RL_Up_Meta_covD
import Theorems.hex_f3.hex_22.Thm_PositivityTheory_RL_Up_Meta_smul_inj
import Theorems.hex_84.hex_51.Thm_PositivityTheory_RL_Up_hasDerivAt_exp_mulVec
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_74.hex_43.Thm_GlobalTheory_RealWeil_quad_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b4.hex_fa.Thm_GlobalTheory_SplitFlip_CondLE_div
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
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
import Theorems.hex_b0.hex_65.Thm_PositivityTheory_RL_Up_good_sup
import Theorems.hex_fd.hex_c9.Thm_PositivityTheory_RL_Up_weak_deriv
import Theorems.hex_5c.hex_8f.Thm_PositivityTheory_RL_eq_exp_of_hasDerivAt
import Theorems.hex_95.hex_cc.Thm_PositivityTheory_RL_hasDerivAt_oneParam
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
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
open GlobalTheory.RealWeil
variable {l : Type} [Fintype l]
variable [DecidableEq l]
attribute [instance] Meta.grp Meta.top
namespace PositivityTheory.RL.Up
theorem _root_.solution (M : Meta l) {G0 : Type} [Group G0] [TopologicalSpace G0] (s : G0 →* Matrix.symplecticGroup l ℝ)
    (hs : Continuous s) (A : G0 →* (Sch l →L[ℂ] Sch l))
    (hA : ∀ g g', M.pr g' = s g → ∃ c : ℂ, A g = c • M.om g')
    (hw : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun g => T (A g f)) :
    ∃ χ : G0 →* ℂ, ContinuousAt χ 1 ∧ ∀ γ : ℝ → G0, Continuous γ → γ 0 = 1 → (∀ s t, γ (s + t) = γ s * γ t) →
      ∀ X ∈ LieAlgebra.Symplectic.sp l ℝ, (∀ t, (s (γ t) : Matrix (l ⊕ l) (l ⊕ l) ℝ) = NormedSpace.exp (t • X)) →
        ∃ z : ℂ, (∀ t : ℝ, χ (γ t) = cexp (2 * z * t)) ∧
          ∀ (T : Sch l →L[ℂ] ℂ) f, HasDerivAt (fun t => T (A (γ t) f)) (T (quad X f + z • f)) 0 := by
  obtain ⟨f0, hf0⟩ := exists_ne (l := l)
  let T0 : Sch l →L[ℂ] ℂ := innerSL ℂ (f0.toLp 2 volume) ∘L toLpCLM ℂ ℂ 2 volume
  have hT0 : T0 f0 ≠ 0 := fun h => hf0 (SchwartzMap.injective_toLp (E := EuclideanSpace ℝ l) (F := ℂ) 2 volume (by
    have : f0.toLp 2 volume = 0 := inner_self_eq_zero.1 h
    show f0.toLp 2 volume = (0 : Sch l).toLp 2 volume
    rw [this, ← toLpCLM_apply (𝕜 := ℂ) (f := 0), map_zero]))
  let n : M.G → ℂ := fun g => T0 (M.om g f0)
  have hn : Continuous n := (innerSL ℂ (f0.toLp 2 volume)).continuous.comp (M.cont f0)
  have hn1 : n 1 = T0 f0 := by simp [n]
  have fib : ∀ g g', M.pr g = M.pr g' → M.om g' = M.om g ∨ M.om g' = -M.om g := fun g g' h => by
    have e : M.om g' = M.om g * M.om (g⁻¹ * g') := by rw [← map_mul, mul_inv_cancel_left]
    rcases M.sgn (g⁻¹ * g') (by rw [map_mul, map_inv, h, inv_mul_cancel]) with h1 | h1 <;> simp [e, h1]
  choose L hL using M.quot.surjective
  choose c hc using fun g => hA g _ (hL (s g))
  have spec : ∀ g g' c', M.pr g' = s g → A g = c' • M.om g' → c g ^ 2 = c' ^ 2 := fun g g' c' h1 h2 => by
    rw [hc] at h2
    rcases fib (L (s g)) g' (by rw [hL, h1]) with h | h
    · rw [h] at h2
      rw [M.smul_inj _ h2]
    · rw [h, smul_neg, ← neg_smul] at h2
      rw [M.smul_inj _ h2, neg_sq]
  let χ : G0 →* ℂ :=
    { toFun := fun g => c g ^ 2
      map_one' := (spec 1 1 1 (by simp) (by simp)).trans (one_pow 2)
      map_mul' := fun a b => (spec (a * b) (L (s a) * L (s b)) (c a * c b) (by simp [hL])
        (by rw [map_mul, map_mul, hc, hc, smul_mul_smul_comm])).trans (mul_pow _ _ _) }
  refine ⟨χ, ?_, fun γ hγ h0 hm X hX hγX => ?_⟩
  · have hN : Continuous fun σ => n (L σ) ^ 2 := by
      rw [M.quot.continuous_iff]
      refine (hn.pow 2).congr fun g => ?_
      rcases fib g (L (M.pr g)) (hL _).symm with h | h <;> simp [n, h]
    have hN1 : n (L (s 1)) ^ 2 ≠ 0 := by
      rcases fib 1 (L (s 1)) (by simp [hL]) with h | h <;> simp only [n, h] <;> simpa using hT0
    have h1 : ContinuousAt (fun g => T0 (A g f0) ^ 2 / n (L (s g)) ^ 2) 1 :=
      ((hw T0 f0).pow 2).continuousAt.div (hN.comp hs).continuousAt hN1
    refine h1.congr ?_
    filter_upwards [(hN.comp hs).continuousAt.eventually_ne hN1] with g hg
    rw [div_eq_iff (show n (L (s g)) ^ 2 ≠ 0 from hg), hc]
    simp [χ, n, mul_pow]
  · obtain ⟨δ, hδ, d0, dm, hδX, hd⟩ := M.line X hX
    have hpr : ∀ t, M.pr (δ t) = s (γ t) := fun t => Subtype.ext ((hδX t).trans (hγX t).symm)
    choose a ha using fun t => hA (γ t) (δ t) (hpr t)
    have a0 : a 0 = 1 := M.smul_inj (δ 0) (by rw [← ha, h0, d0]; simp)
    have am : ∀ s t, a (s + t) = a s * a t := fun s t => M.smul_inj (δ (s + t)) (by
      rw [← ha, hm, dm, map_mul, map_mul, ha, ha, smul_mul_smul_comm])
    have ac0 : ContinuousAt a 0 := by
      have hne : n (δ 0) ≠ 0 := by rw [d0, hn1]; exact hT0
      have h1 : ContinuousAt (fun t => T0 (A (γ t) f0) / n (δ t)) 0 :=
        ((hw T0 f0).comp hγ).continuousAt.div (hn.comp hδ).continuousAt hne
      refine h1.congr ?_
      filter_upwards [(hn.comp hδ).continuousAt.eventually_ne hne] with t ht
      rw [div_eq_iff (show n (δ t) ≠ 0 from ht), ha]
      simp [n]
    have ac : Continuous a := continuous_iff_continuousAt.2 fun u => by
      have h1 : ContinuousAt (fun t => a (t - u) * a u) u :=
        (ContinuousAt.comp (f := fun t => t - u) (by simpa using ac0) (by fun_prop)).mul continuousAt_const
      exact h1.congr (.of_forall fun t => by simp only [← am, sub_add_cancel])
    obtain ⟨z, hz⟩ := hasDerivAt_oneParam a ac a0 am
    refine ⟨z, fun t => ?_, fun T => ?_⟩
    · show c (γ t) ^ 2 = _
      rw [spec _ _ _ (hpr t) (ha t), eq_exp_of_hasDerivAt a a0 am hz t, ← Complex.exp_eq_exp_ℂ, sq, ← Complex.exp_add]
      congr 1
      rw [real_smul]
      ring
    · have U0 : A (γ 0) = 1 := by rw [h0, map_one]
      refine weak_deriv (fun t => A (γ t)) (quad X + z • 1) U0
        (good_sup _ _ U0 (fun s t => by rw [hm, map_mul]) (fun f => ?_) (fun u => ?_) fun T f => (hw T f).comp hγ) X
        (fun t w => NormedSpace.exp (t • -X) *ᵥ w) (fun w => by simp) (fun w b => ?_) (fun t w => ?_) (fun w => ?_) T
      · have := hz.smul (hd f)
        simp only [a0, d0, map_one, one_smul] at this
        refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
        · simp only [← toLpCLM_apply (𝕜 := ℂ), ← map_smul, ← map_add]
          rfl
        · simp only [ha]
          exact map_smul (toLpCLM ℂ ℂ 2 volume) (a t) (M.om (δ t) f)
      · obtain ⟨L, hL⟩ := M.bdd (δ u)
        refine ⟨a u • L, fun f => ?_⟩
        rw [ContinuousLinearMap.smul_apply, ← hL, ha]
        exact map_smul (toLpCLM ℂ ℂ 2 volume) (a u) (M.om (δ u) f)
      · simpa [neg_mulVec] using hasDerivAt_exp_mulVec (-X) w b
      · simp only [ha, smul_mul_assoc, mul_smul_comm]
        rw [M.covD, hδX, mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
          (((Commute.refl X).neg_right.smul_left t).smul_right t)]
        simp
      · rw [← quad_comm hX]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        abel
end PositivityTheory.RL.Up
