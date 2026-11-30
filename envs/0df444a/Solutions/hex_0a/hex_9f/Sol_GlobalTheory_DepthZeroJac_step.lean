-- Prove2me | solution 1 for GlobalTheory.DepthZeroJac.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:10:40.714492+00:00
-- url     : https://prove2.me/submissions/93316c70-52d9-4581-bf74-95f17a87d4e7

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_DepthZeroJac_mem_fixed_sup
import Theorems.hex_cb.hex_68.Thm_GlobalTheory_DepthZeroJac_apply_mem_twKer_of_normalizer
import Theorems.hex_c7.hex_a3.Thm_GlobalTheory_DepthZeroJac_mem_normalizer_KOne
import Theorems.hex_80.hex_4d.Thm_GlobalTheory_DepthZeroJac_repF_red
import Theorems.hex_a5.hex_c8.Thm_GlobalTheory_DepthZeroJac_pr_mul_pr
import Theorems.hex_83.hex_8b.Thm_GlobalTheory_DepthZeroJac_qr_mul_qr
import Theorems.hex_02.hex_a5.Thm_GlobalTheory_DepthZeroJac_pr_mul_qr
import Theorems.hex_99.hex_92.Thm_GlobalTheory_DepthZeroJac_qr_mul_pr
import Theorems.hex_92.hex_3f.Thm_GlobalTheory_DepthZeroJac_mem_U_iff
import Theorems.hex_57.hex_79.Thm_P2M_GlobalTheory_DepthZeroJac_mem_U_iff__04717dcd877f
import Theorems.hex_77.hex_f1.Thm_GlobalTheory_DepthZeroJac_comm_pr_of_side
import Theorems.hex_e5.hex_13.Thm_GlobalTheory_DepthZeroJac_dia_add
import Theorems.hex_be.hex_66.Thm_GlobalTheory_DepthZeroJac_exists_lift
import Theorems.hex_1e.hex_4d.Thm_GlobalTheory_DepthZeroJac_red_sub_apply
import Theorems.hex_c7.hex_b7.Thm_GlobalTheory_DepthZeroJac_intM_incl
import Theorems.hex_48.hex_d3.Thm_GlobalTheory_DepthZeroJac_conj_KOne_mem
import Theorems.hex_d1.hex_c7.Thm_GlobalTheory_DepthZeroJac_conj_lower_mem
import Theorems.hex_ef.hex_c7.Thm_GlobalTheory_DepthZeroJac_conj_upper_intM
import Theorems.hex_f6.hex_c0.Thm_GlobalTheory_DepthZeroJac_exists_factor
import Theorems.hex_c7.hex_c1.Thm_GlobalTheory_DepthZeroJac_comm_dia
import Theorems.hex_8b.hex_fe.Thm_GlobalTheory_DepthZeroJac_apply_conj
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_db.hex_90.Thm_GlobalTheory_IwahoriInj_exists_factor
import Theorems.hex_7e.hex_d3.Thm_GlobalTheory_IwahoriInj_mem_fixed
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_b0.hex_01.Thm_GlobalTheory_OppRad_S_apply
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_OppRad_S_conj
import Theorems.hex_4a.hex_ea.Thm_GlobalTheory_OppRad_S_left
import Theorems.hex_01.hex_f3.Thm_GlobalTheory_OppRad_conj_mem
import Theorems.hex_f4.hex_bf.Thm_GlobalTheory_OppRad_inv_rel
import Theorems.hex_41.hex_bb.Thm_GlobalTheory_OppRad_matrix_regular
import Theorems.hex_07.hex_11.Thm_GlobalTheory_OppRad_oppInj
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_OppRad_un_val
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] GlobalTheory.OppRad.un_val
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n s : ℕ} {d : Fin s → ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {e : (Σ a, Fin (d a)) ≃ Fin n} {π : Representation ℂ (GL (Fin n) k) V} {c : k} {hc : c ≠ 0}
  (hc1 : Deep 1 c) (hc2 : Deep (-1) c⁻¹)
include hc1 hc2
namespace GlobalTheory.DepthZeroJac
theorem _root_.solution {T : Finset (Fin s)} (hT : ∀ a b : Fin s, a ≤ b → b ∈ T → a ∈ T) {C : Fin s → ℕ}
    (hC : ∀ a ∈ T, ∀ b ∉ T, C b ≤ C a) (ih : Claim e π hc C) : Claim e π hc (fun a => C a + ind T a) := by
  classical
  intro w hw hwk
  set D := dia e hc (ind T) with hD
  have hdia : dia e hc (fun a => C a + ind T a) = dia e hc C * D := dia_add e hc C (ind T)
  have hx1 : π D w ∈ fixed π (KOne k (Fin n)) := mem_fixed.2 fun g hg => by
    rw [apply_conj hc1 hc2, mem_fixed.1 hw _ (conj_KOne_mem hc1 hc2 hT hg)]
  let X : fixed π (KOne k (Fin n)) := ⟨π D w, hx1⟩
  have hX : ∀ u ∈ GlobalTheory.OppRad.U (qr e T 𝓀[k]) (pr e T 𝓀[k]), repF π u X = X := by
    intro u hu
    obtain ⟨a, rfl, ha, -⟩ := exists_lift (Z := fun i j => blk e i ∉ T ∧ blk e j ∈ T)
      (fun i l j h1 h2 => h2.1 h1.2) u ((mem_U_iff' e T u).1 hu)
    refine Subtype.ext ?_
    rw [repF_red]
    show π (incl k n a) (π D w) = π D w
    rw [apply_conj hc1 hc2, mem_fixed.1 hw _ (Subgroup.mem_sup_left (conj_lower_mem hc1 hc2 (intM_incl a) ha))]
  set W := GlobalTheory.OppRad.S (repF π) (GlobalTheory.OppRad.U (pr e T 𝓀[k]) (qr e T 𝓀[k])) X with hW
  have hW2 : π (dia e hc C) (W : V) ∈ twKer π (KOne k (Fin n)) 1 := by
    haveI := Fintype.ofFinite (GlobalTheory.OppRad.U (pr e T 𝓀[k]) (qr e T 𝓀[k]))
    rw [hW, GlobalTheory.OppRad.S_apply, Submodule.coe_sum, map_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    obtain ⟨a, hau, ha, hai⟩ := exists_lift (Z := fun i j => blk e i ∈ T ∧ blk e j ∉ T)
      (fun i l j h1 h2 => h1.2 h2.1) u.1 ((mem_U_iff e T u.1).1 u.2)
    rw [← hau, repF_red]
    have hKO : dia e hc C * incl k n a * (dia e hc C)⁻¹ ∈ KO k (Fin n) := by
      refine mem_KO.2 ⟨conj_upper_intM hc1 hc2 hC (intM_incl a) ha, ?_⟩
      have : (dia e hc C * incl k n a * (dia e hc C)⁻¹)⁻¹ = dia e hc C * incl k n a⁻¹ * (dia e hc C)⁻¹ := by
        rw [map_inv]; group
      rw [this]
      exact conj_upper_intM hc1 hc2 hC (intM_incl _) hai
    have hx : π (dia e hc C) (π D w) ∈ twKer π (KOne k (Fin n)) 1 := by
      rw [← Module.End.mul_apply, ← map_mul, ← hdia]; exact hwk
    have : π (dia e hc C) (π (incl k n a) (π D w)) =
        π (dia e hc C * incl k n a * (dia e hc C)⁻¹) (π (dia e hc C) (π D w)) := by
      have e4 : dia e hc C * incl k n a * (dia e hc C)⁻¹ * dia e hc C = dia e hc C * incl k n a := by group
      conv_rhs => rw [← Module.End.mul_apply, ← map_mul, e4, map_mul, Module.End.mul_apply]
    rw [show ((X : fixed π (KOne k (Fin n))) : V) = π D w from rfl, this]
    exact apply_mem_twKer_of_normalizer (mem_normalizer_KOne hKO) hx
  have hW1 : (W : V) ∈ fixed π (Gp e) := by
    refine mem_fixed_sup W.2 (mem_fixed.2 fun g hg => ?_)
    obtain ⟨gm, gc, rfl, hgm, hgc, hgm1, hgc1⟩ := exists_factor hT hg
    obtain ⟨b, rfl⟩ := hgm.2
    obtain ⟨a, rfl⟩ := hgc
    have hua : red k n a ∈ GlobalTheory.OppRad.U (pr e T 𝓀[k]) (qr e T 𝓀[k]) :=
      (mem_U_iff e T _).2 fun i j h => red_sub_apply (hgc1 i j h)
    obtain ⟨hp, hq⟩ := comm_pr_of_side e T (A := 𝓀[k]) (u := (red k n b).val)
      fun i j h => red_sub_apply (hgm1 i j h)
    have hbX : repF π (red k n b) X = X := by
      refine Subtype.ext ?_
      rw [repF_red]
      show π (incl k n b) (π D w) = π D w
      rw [← Module.End.mul_apply, ← map_mul, comm_dia hc hgm1, map_mul, Module.End.mul_apply,
        mem_fixed.1 hw _ (Subgroup.mem_sup_right hgm)]
    have h1 : π (incl k n a) (W : V) = W := by
      rw [← repF_red π a W, hW, GlobalTheory.OppRad.S_left hua]
    have h2 : repF π (red k n b) W = W := by
      rw [hW, GlobalTheory.OppRad.S_conj (fun u hu => GlobalTheory.OppRad.conj_mem hp hq hu)
        (fun u hu => GlobalTheory.OppRad.conj_mem (GlobalTheory.OppRad.inv_rel hp) (GlobalTheory.OppRad.inv_rel hq) hu), hbX]
    rw [map_mul, Module.End.mul_apply, h1, ← repF_red, h2]
  have hW0 : W = 0 := by
    apply Subtype.ext
    simpa using ih _ hW1 hW2
  have hX0 : X = 0 := GlobalTheory.OppRad.oppInj GlobalTheory.OppRad.matrix_regular (qr_mul_qr e T) (pr_mul_pr e T)
    (qr_mul_pr e T) (pr_mul_qr e T) X hX hW0
  have h3 : π D w = 0 := congrArg Subtype.val hX0
  have := congrArg (π D⁻¹) h3
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, map_zero] at this
end GlobalTheory.DepthZeroJac
