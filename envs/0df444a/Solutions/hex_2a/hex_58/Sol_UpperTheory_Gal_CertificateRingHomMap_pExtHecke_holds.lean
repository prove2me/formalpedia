-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.pExtHecke_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:09.231157+00:00
-- url     : https://prove2.me/submissions/b4563d02-00a5-4afd-a441-0b1493074253

import Mathlib
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PExtHecke
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f7.hex_3b.Thm_Formalism_UG_P_finite_supp
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
import Theorems.hex_62.hex_e2.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_single
import Theorems.hex_40.hex_bc.Thm_UpperTheory_Gal_CertificateRingHomMap_wop_zero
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
attribute [local simp] UpperTheory.Gal.CertificateRingHomMap.wop_single
attribute [local simp] UpperTheory.Gal.CertificateRingHomMap.wop_zero


section
open Module
universe u v
namespace UpperTheory.Gal.CertificateRingHomMap.ExtensionHeckeOperators
open GlobalTheory.LKDef.HeckeTraceForms
variable {H A : Type} [Group H] [Group A]
private theorem finsum_comp_inj {α β M : Type*} [AddCommMonoid M] {m : α → β}
    (hm : Function.Injective m) (f : β → M) (hs : Function.support f ⊆ Set.range m) :
    ∑ᶠ b, f b = ∑ᶠ a, f (m a) := by
  rw [← finsum_mem_range hm, ← finsum_mem_inter_support, Set.inter_eq_right.2 hs, finsum_mem_support]
private theorem mk_injective (c : H →* A) (K : Subgroup H) {w : H} (hw : ∀ g, w * g = g * w) :
    Function.Injective (fun q : c.ker ⧸ K.subgroupOf c.ker =>
      (QuotientGroup.mk ((q.out : H) * w) : H ⧸ K)) := by
  intro a b hab
  have h1 : ((a.out : H) * w)⁻¹ * ((b.out : H) * w) ∈ K := QuotientGroup.eq.1 hab
  have e : ((a.out : H) * w)⁻¹ * ((b.out : H) * w) = (a.out : H)⁻¹ * (b.out : H) := by
    rw [← hw (a.out : H), ← hw (b.out : H)]; group
  rw [e] at h1
  have h2 : (a.out)⁻¹ * b.out ∈ K.subgroupOf c.ker := Subgroup.mem_subgroupOf.2 (by simpa using h1)
  calc a = QuotientGroup.mk a.out := (QuotientGroup.out_eq' a).symm
    _ = QuotientGroup.mk b.out := QuotientGroup.eq.2 h2
    _ = b := QuotientGroup.out_eq' b
private theorem out_inv {X : Type*} (K : Subgroup H) {G : H → X} (hG : ∀ k ∈ K, ∀ g, G (g * k) = G g)
    (x : H) : G ((QuotientGroup.mk x : H ⧸ K).out) = G x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hk]; exact hG k k.2 x
private theorem mem_range_mk (c : H →* A) (K : Subgroup H) {w : H} (hw : ∀ g, w * g = g * w) {F : H → ℂ}
    (hsup : ∀ g, F g ≠ 0 → ∃ u k, c u = 1 ∧ k ∈ K ∧ g = u * w * k) (h : H ⧸ K) (hh : F h.out ≠ 0) :
    h ∈ Set.range (fun q : c.ker ⧸ K.subgroupOf c.ker =>
      (QuotientGroup.mk ((q.out : H) * w) : H ⧸ K)) := by
  obtain ⟨u, k, hu, hk, e⟩ := hsup _ hh
  have huk : u ∈ c.ker := MonoidHom.mem_ker.2 hu
  obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf c.ker) (⟨u, huk⟩ : c.ker)
  refine ⟨QuotientGroup.mk ⟨u, huk⟩, ?_⟩
  have e1 : (((QuotientGroup.mk ⟨u, huk⟩ : c.ker ⧸ K.subgroupOf c.ker).out : c.ker) : H)
      = u * ((k' : c.ker) : H) := by
    rw [hk']; rfl
  have e2 : h = (QuotientGroup.mk (u * w) : H ⧸ K) :=
    calc h = QuotientGroup.mk h.out := (QuotientGroup.out_eq' h).symm
      _ = QuotientGroup.mk (u * w * k) := by rw [← e]
      _ = QuotientGroup.mk (u * w) := QuotientGroup.mk_mul_of_mem _ hk
  have e3 : u * ((k' : c.ker) : H) * w = u * w * ((k' : c.ker) : H) := by
    rw [mul_assoc, ← hw, mul_assoc]
  show (QuotientGroup.mk (((QuotientGroup.mk ⟨u, huk⟩ : c.ker ⧸ K.subgroupOf c.ker).out : H) * w) : H ⧸ K) = h
  rw [e1, e3, e2]
  exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.1 k'.2)
private theorem hecke_eq {V : Type} [AddCommGroup V] [Module ℂ V] (c : H →* A) (K : Subgroup H) {w : H}
    (hw : ∀ g, w * g = g * w) {F : H → ℂ} (hFK : ∀ k ∈ K, ∀ g, F (g * k) = F g)
    (hsup : ∀ g, F g ≠ 0 → ∃ u k, c u = 1 ∧ k ∈ K ∧ g = u * w * k)
    (Φ : H → V) (hΦ : ∀ k ∈ K, ∀ g, Φ (g * k) = Φ g) (g : H) :
    ∑ᶠ h : H ⧸ K, F h.out • Φ (g * h.out) =
      ∑ᶠ q : c.ker ⧸ K.subgroupOf c.ker, F ((q.out : H) * w) • Φ (g * ((q.out : H) * w)) := by
  rw [finsum_comp_inj (mk_injective c K hw) (fun h : H ⧸ K => F h.out • Φ (g * h.out))]
  · refine finsum_congr fun q => ?_
    have hG : ∀ k ∈ K, ∀ x, Φ (g * (x * k)) = Φ (g * x) := fun k hk x => by
      rw [← mul_assoc, hΦ k hk]
    show F (QuotientGroup.mk ((q.out : H) * w) : H ⧸ K).out •
        Φ (g * (QuotientGroup.mk ((q.out : H) * w) : H ⧸ K).out) = _
    rw [out_inv K hFK, out_inv K (G := fun x => Φ (g * x)) hG]
  · intro h hh
    refine mem_range_mk c K hw hsup h fun h0 => hh ?_
    simp [h0]
private theorem finite_supp (c : H →* A) (K : Subgroup H) {w : H} (hw : ∀ g, w * g = g * w) {F : H → ℂ}
    (hFK : ∀ k ∈ K, ∀ g, F (g * k) = F g) (hfin : Set.Finite {h : H ⧸ K | F h.out ≠ 0}) :
    Set.Finite {q : c.ker ⧸ K.subgroupOf c.ker | F ((q.out : H) * w) ≠ 0} := by
  refine (hfin.preimage (mk_injective c K hw).injOn).subset fun q hq => ?_
  show F (QuotientGroup.mk ((q.out : H) * w) : H ⧸ K).out ≠ 0
  rw [out_inv K hFK]
  exact hq
private theorem exists_r {V : Type} [AddCommGroup V] [Module ℂ V] (c : H →* A) (K : Subgroup H) {w : H}
    (hw : ∀ g, w * g = g * w) {F : H → ℂ} (hFK : ∀ k ∈ K, ∀ g, F (g * k) = F g)
    (hfin : Set.Finite {h : H ⧸ K | F h.out ≠ 0}) :
    ∃ r : H →₀ ℂ, (∀ u ∈ r.support, c u = 1) ∧ ∀ (Ψ : H → V) (g : H),
      rop r Ψ g = ∑ᶠ q : c.ker ⧸ K.subgroupOf c.ker, F ((q.out : H) * w) • Ψ (g * (q.out : H)) := by
  classical
  have hs := finite_supp c K hw hFK hfin
  refine ⟨∑ q ∈ hs.toFinset, Finsupp.single (q.out : H) (F ((q.out : H) * w)), fun u hu => ?_,
    fun Ψ g => ?_⟩
  · obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hu)
    have : u = (q.out : H) := by simpa using Finsupp.support_single_subset hq
    rw [this]
    exact MonoidHom.mem_ker.1 q.out.2
  · unfold rop
    rw [← Finsupp.sum_finset_sum_index (h := fun u (a : ℂ) => a • Ψ (g * u)) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
    rw [finsum_eq_sum_of_support_subset (s := hs.toFinset)]
    · refine Finset.sum_congr rfl fun q _ => ?_
      exact Finsupp.sum_single_index (zero_smul _ _)
    · intro q hq
      have : F ((q.out : H) * w) ≠ 0 := fun h0 => hq (by simp [h0])
      simpa using this
end UpperTheory.Gal.CertificateRingHomMap.ExtensionHeckeOperators
end

set_option autoImplicit false
open Module
universe u v
open UpperTheory.Gal.CertificateRingHomMap.ExtensionHeckeOperators GlobalTheory.LKDef.HeckeTraceForms
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution :
    UpperTheory.Gal.CertificateRingHomMap.ExtEig → UpperTheory.Gal.CertificateRingHomMap.ExtHecke := by
  intro hE Γ H A Z V _ _ _ _ _ _ ι K ξ _ c ζ hζ φ hφ hne J F z T θ hT hFK hfin hsup hθ
  have hw : ∀ j, ∀ g, ζ (z j) * g = g * ζ (z j) := fun j => hζ (z j)
  have mem : ∀ Ψ : H → V, Ψ ∈ forms ι K ξ ↔
      ((∀ γ g, Ψ (ι γ * g) = ξ γ (Ψ g)) ∧ ∀ k ∈ K, ∀ g, Ψ (g * k) = Ψ g) := fun _ => Iff.rfl
  have hFK' : ∀ j, ∀ k ∈ K, ∀ g, F j (g * k) = F j g := hFK
  choose r hr1 hr2 using fun j => exists_r (V := V) c K (hw j) (hFK' j) (hfin j)
  have hT' : ∀ j (Ψ : forms ι K ξ) g, (T j Ψ : H → V) g = rop (r j) (Ψ : H → V) (g * ζ (z j)) := by
    intro j Ψ g
    rw [hT j Ψ g, hecke_eq c K (hw j) (hFK' j) (hsup j) (Ψ : H → V) ((mem _).1 Ψ.2).2, hr2]
    refine finsum_congr fun q => ?_
    rw [mul_assoc g (ζ (z j)), hw j]
  have hpres : ∀ j, ∀ Φ ∈ forms ι K ξ, rop (r j) Φ ∈ forms ι K ξ := by
    intro j Φ hΦ
    have e : ∀ g, rop (r j) Φ g = (T j ⟨Φ, hΦ⟩ : H → V) (g * (ζ (z j))⁻¹) := by
      intro g
      rw [hT']
      simp
    have hf := (mem _).1 (T j ⟨Φ, hΦ⟩).2
    refine (mem _).2 ⟨fun γ g => ?_, fun k hk g => ?_⟩
    · rw [e, e, mul_assoc]
      exact hf.1 γ _
    · have hc : (ζ (z j))⁻¹ * k = k * (ζ (z j))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hw j k, mul_inv_cancel_right]
      rw [e, e, mul_assoc, ← hc, ← mul_assoc]
      exact hf.2 k hk _
  obtain ⟨Φ, hΦ, hne', hev, ψ, hψ⟩ := hE Γ H A Z V ι K ξ c ζ hζ φ hφ hne J r θ hr1 hpres
    (fun j u hu => by rw [hr2]; exact hθ j u hu)
  refine ⟨⟨Φ, hΦ⟩, fun h => hne' (congrArg Subtype.val h), ψ, hψ, fun j => ?_⟩
  apply Subtype.ext
  funext g
  rw [hT', hev j]
  show θ j • Φ (g * ζ (z j)) = (θ j * (ψ (z j) : ℂ)) • Φ g
  rw [hψ.1, mul_smul]
end UpperTheory.Gal.CertificateRingHomMap
