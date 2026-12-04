-- Prove2me | solution 1 for Formalism.L2.Ker.KS.kappa_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:13:47.011376+00:00
-- url     : https://prove2.me/submissions/7137844d-81f7-4cb3-81e9-657d5e172a9e

import Definitions.hex_b0.hex_dc.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapVal
import Definitions.hex_f8.hex_f8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapDet
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Theorems.hex_60.hex_91.Thm_Formalism_L2_Ker_KS_liftOneFormsToCompatible_apply
import Theorems.hex_62.hex_00.Thm_Formalism_L2_Ker_KS_conjugate_embedding_apply
import Theorems.hex_71.hex_43.Thm_Formalism_L2_Ker_KS_rt_norm_pow
import Theorems.hex_41.hex_4f.Thm_Formalism_L2_Ker_KS_kappa_norm_split
import Theorems.hex_8d.hex_b9.Thm_Formalism_L2_Ker_KS_zpow_aux
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_68.hex_51.Thm_Formalism_G_LogP_hX0
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_2a.Thm_Formalism_L2_Ker_KS_conj_pi_not_mem
import Theorems.hex_bf.hex_16.Thm_Formalism_L2_Ker_KS_detRel_unitary
import Theorems.hex_e2.hex_88.Thm_Formalism_L2_Ker_KS_exists_conj
import Theorems.hex_19.hex_eb.Thm_Formalism_L2_Ker_KS_norm_eq_one_of_not_mem
import Theorems.hex_c1.hex_73.Thm_Formalism_L2_Ker_KS_norm_pow_eq
import Theorems.hex_34.hex_71.Thm_Formalism_L2_Ker_KS_pi_dichotomy
import Theorems.hex_53.hex_5d.Thm_Formalism_L2_Ker_KapChoice_pi_ne_zero
import Theorems.hex_f1.hex_fe.Thm_Formalism_L2_Ker_classNumber_ne
import Theorems.hex_da.hex_6e.Thm_Formalism_L2_Ker_conj_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (stdLat pow4 imgLat relIdx IsIsom IsSelfDual)
variable {D : D7}
variable {γ₀ : IsoK D} (k : KapChoice γ₀)
namespace Formalism.L2.Ker.KS
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (hs : SplitK D p) :
    ‖ι k.kappa‖ ^ 2 * ‖ι (D.host.φ₀ (((k.gaP p).detRel γ₀ : D.host.K) : D.host.E))‖ = 1 := by
  set x : D.host.K := (k.gaP p).detRel γ₀ with hx
  have hU := detRel_unitary (k.gaP p) γ₀
  rw [← hx] at hU
  have hX0 : D.host.φ₀ (x : D.host.E) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hU; exact zero_ne_one hU
  have hx0 : x ≠ 0 := by
    rintro h0
    apply hX0
    rw [h0]; simp
  have hh : classNumber D.host.K ≠ 0 := classNumber_ne D
  obtain ⟨b, hb⟩ := exists_conj (k.pi p)
  have hbn := conj_pi_not_mem k p hp.out hs b hb
  have hgen := k.pi_gen p hp.out hs
  have hrt := rt_norm_pow k ι p hp.out hs
  have hy : k.yP p = -WithZero.log ((k.pp p).valuation D.host.K x) := rfl
  rw [kappa_norm_split k ι hs]
  refine (pow_eq_one_iff_of_nonneg (by positivity) hh).1 ?_
  rw [zpow_aux, hrt]
  rcases pi_dichotomy k p hp.out hs ι with hlt | hlt
  · have hlt1 : ‖f1 ι ((k.pi p : 𝓞 D.host.K) : D.host.K)‖ < 1 := hlt
    have e1 := norm_pow_eq (f1 ι) (k.pp p) (k.pi p) _ hgen hlt1 hx0
    have e2 := norm_eq_one_of_not_mem (f1 ι) (k.pp p) (k.pi p) _ hgen hlt1 hbn
    have e3 : f2 ι ((k.pi p : 𝓞 D.host.K) : D.host.K) = f1 ι (b : D.host.K) := by
      rw [conjugate_embedding_apply, liftOneFormsToCompatible_apply, hb]
    rw [e3, e2, div_one]
    rw [liftOneFormsToCompatible_apply] at e1
    rw [e1, ← hy, ← zpow_add₀ (by
      intro h0
      have := norm_eq_zero.1 h0
      have h1 := (map_eq_zero (f1 ι)).1 this
      exact k.pi_ne_zero p hp.out hs (by exact_mod_cast h1))]
    simp
  · have hlt2 : ‖f2 ι ((k.pi p : 𝓞 D.host.K) : D.host.K)‖ < 1 := by rw [conjugate_embedding_apply]; exact hlt
    have e1 := norm_pow_eq (f2 ι) (k.pp p) (k.pi p) _ hgen hlt2 hx0
    have e2 := norm_eq_one_of_not_mem (f2 ι) (k.pp p) (k.pi p) _ hgen hlt2 hbn
    have e3 : f1 ι ((k.pi p : 𝓞 D.host.K) : D.host.K) = f2 ι (b : D.host.K) := by
      rw [conjugate_embedding_apply, liftOneFormsToCompatible_apply, hb, conj_conj]
    have e4 : ‖f2 ι x‖ = ‖ι (D.host.φ₀ (x : D.host.E))‖⁻¹ := by
      have : ‖ι (D.host.φ₀ (x : D.host.E))‖ * ‖f2 ι x‖ = 1 := by
        show _ * ‖ι ((starRingEnd ℂ) (D.host.φ₀ (x : D.host.E)))‖ = 1
        rw [← norm_mul, ← map_mul, hU, map_one, norm_one]
      exact eq_inv_of_mul_eq_one_right this
    have hA0 : ‖f2 ι ((k.pi p : 𝓞 D.host.K) : D.host.K)‖ ≠ 0 := by
      intro h0
      have := norm_eq_zero.1 h0
      have h1 := (map_eq_zero (f2 ι)).1 this
      exact k.pi_ne_zero p hp.out hs (by exact_mod_cast h1)
    rw [e3, e2]
    rw [e4, inv_pow, ← hy] at e1
    have e5 : ‖ι (D.host.φ₀ (x : D.host.E))‖ ^ classNumber D.host.K
        = (‖f2 ι ((k.pi p : 𝓞 D.host.K) : D.host.K)‖ ^ (k.yP p))⁻¹ := by rw [← e1, inv_inv]
    rw [e5, one_div, inv_zpow, zpow_neg, inv_inv]
    exact mul_inv_cancel₀ (zpow_ne_zero _ hA0)
end Formalism.L2.Ker.KS
