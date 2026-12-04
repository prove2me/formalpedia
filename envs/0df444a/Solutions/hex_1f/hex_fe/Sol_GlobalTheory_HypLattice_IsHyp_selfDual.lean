-- Prove2me | solution 1 for GlobalTheory.HypLattice.IsHyp.selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:31.976496+00:00
-- url     : https://prove2.me/submissions/8816dc16-33b7-4ac2-aaa2-a62e3f97ba8c

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_HypLattice_star_mem_int
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_HypLattice_mem_one_iff_range
import Theorems.hex_d8.hex_61.Thm_GlobalTheory_HypLattice_star_mem_inv
import Theorems.hex_91.hex_97.Thm_GlobalTheory_HypLattice_smul_mem_idealSum
import Theorems.hex_d4.hex_10.Thm_GlobalTheory_HypLattice_mem_idealSum
import Theorems.hex_5e.hex_db.Thm_GlobalTheory_HypLattice_fg_idealSum
import Theorems.hex_cf.hex_25.Thm_GlobalTheory_HypLattice_mem_span_idealSum
import Theorems.hex_4b.hex_52.Thm_GlobalTheory_HypLattice_hT_swap
import Theorems.hex_f5.hex_b3.Thm_GlobalTheory_HypLattice_IsHyp_proj_mem
import Theorems.hex_0b.hex_93.Thm_GlobalTheory_HypLattice_IsHyp_pairing
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Y : HSpace E} {ρ : ℕ}
variable {U : Submodule E Y.V} {e f : Fin ρ → Y.V}
namespace GlobalTheory.HypLattice
namespace IsHyp
theorem _root_.solution (H : IsHyp Y U e f) {L : Submodule (𝓞 E) Y.V} (hfg : L.FG)
    (hsp : Submodule.span E (L : Set Y.V) = U)
    (hL : ∀ y ∈ U, y ∈ L ↔ ∀ x ∈ L, Y.hD x y ∈ (algebraMap (𝓞 E) E).range)
    {J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E} (hJ0 : ∀ i, J i ≠ 0) (hJ : ∀ i, ∀ x ∈ J i, star x ∈ J i) :
    Submodule.IsLattice E (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹) ∧
      ∀ y, y ∈ (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹) ↔
        ∀ x ∈ (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹), Y.hT x y ∈ (algebraMap (𝓞 E) E).range := by
  have hLU : ∀ x ∈ L, x ∈ U := fun x hx => hsp ▸ Submodule.subset_span hx
  have hdec : ∀ y : Y.V, y = ∑ i, Y.hT (f i) y • e i + (y - ∑ i, Y.hT (f i) y • e i - ∑ i, Y.hT (e i) y • f i) +
      ∑ i, Y.hT (e i) y • f i := fun y => by abel
  have hmem : ∀ y, y ∈ (idealSum Y e J ⊔ L ⊔ idealSum Y f fun i => (J i)⁻¹) →
      ∃ β γ : Fin ρ → E, ∃ w ∈ L, (∀ i, β i ∈ J i) ∧ (∀ i, γ i ∈ (J i)⁻¹) ∧
        y = ∑ i, β i • e i + w + ∑ i, γ i • f i := by
    intro y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨β, hβ, rfl⟩ := mem_idealSum.1 hb
    obtain ⟨γ, hγ, rfl⟩ := mem_idealSum.1 hc
    exact ⟨β, γ, w, hw, hβ, hγ, rfl⟩
  refine ⟨⟨((fg_idealSum e J).sup hfg).sup (fg_idealSum f _), ?_⟩, fun y => ⟨fun hy x hx => ?_, fun hy => ?_⟩⟩
  · rw [eq_top_iff]
    intro y _
    rw [hdec y]
    refine add_mem (add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_) ?_)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    · exact Submodule.span_mono (SetLike.coe_subset_coe.2 (le_sup_left.trans le_sup_left)) (mem_span_idealSum e hJ0 i)
    · have := H.proj_mem y
      rw [← hsp] at this
      exact Submodule.span_mono (SetLike.coe_subset_coe.2 (le_sup_right.trans le_sup_left)) this
    · exact Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_right)
        (mem_span_idealSum f (fun i => inv_ne_zero (hJ0 i)) i)
  · obtain ⟨β, γ, w, hw, hβ, hγ, rfl⟩ := hmem y hy
    obtain ⟨β', γ', w', hw', hβ', hγ', rfl⟩ := hmem x hx
    rw [H.pairing β γ β' γ' (hLU w hw) (hLU w' hw')]
    refine add_mem (add_mem (sum_mem fun i _ => ?_) ?_) (sum_mem fun i _ => ?_)
    · rw [mul_comm]
      exact mem_one_iff_range.1 ((FractionalIdeal.mem_inv_iff (hJ0 i)).1 (hγ i) _ (hJ i _ (hβ' i)))
    · exact (hL w' (hLU w' hw')).1 hw' w hw
    · exact mem_one_iff_range.1 ((FractionalIdeal.mem_inv_iff (hJ0 i)).1
        (star_mem_inv (hJ0 i) (hJ i) _ (hγ' i)) _ (hβ i))
  · rw [hdec y]
    refine add_mem (Submodule.mem_sup_left (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)))
      (Submodule.mem_sup_right ?_)
    · refine mem_idealSum.2 ⟨_, fun i => ?_, rfl⟩
      rw [← inv_inv (J i), FractionalIdeal.mem_inv_iff (inv_ne_zero (hJ0 i))]
      intro a ha
      have := hy (star a • f i) (Submodule.mem_sup_right
        (smul_mem_idealSum f (J := fun i => (J i)⁻¹) i (star_mem_inv (hJ0 i) (hJ i) _ ha)))
      rw [mem_one_iff_range, mul_comm]
      simpa only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, smul_eq_mul] using this
    · rw [hL _ (H.proj_mem y)]
      intro x hx
      have := star_mem_int (hy x (Submodule.mem_sup_left (Submodule.mem_sup_right hx)))
      have h1 : ∀ i, Y.hT (e i) x = 0 := fun i => ((H.mem x).1 (hLU x hx) i).1
      have h2 : ∀ i, Y.hT (f i) x = 0 := fun i => ((H.mem x).1 (hLU x hx) i).2
      rw [← hT_swap] at this
      have h3 : Y.hD x (y - ∑ i, Y.hT (f i) y • e i - ∑ i, Y.hT (e i) y • f i) = Y.hT y x := by
        simp [HSpace.hD, map_sum, LinearMap.sum_apply, h1, h2]
      rwa [h3]
    · refine mem_idealSum.2 ⟨_, fun i => ?_, rfl⟩
      rw [FractionalIdeal.mem_inv_iff (hJ0 i)]
      intro a ha
      have := hy (star a • e i) (Submodule.mem_sup_left (Submodule.mem_sup_left
        (smul_mem_idealSum e i (hJ i _ ha))))
      rw [mem_one_iff_range, mul_comm]
      simpa only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, star_star, smul_eq_mul] using this
end IsHyp
end GlobalTheory.HypLattice
