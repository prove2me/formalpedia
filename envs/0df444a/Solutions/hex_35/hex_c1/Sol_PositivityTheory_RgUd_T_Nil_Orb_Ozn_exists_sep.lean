-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Ozn.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:35:16.577553+00:00
-- url     : https://prove2.me/submissions/4500a277-97af-4243-acf5-f53e7be52017

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisExtra
import Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
import Theorems.hex_6a.hex_86.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isCompact_ball
import Theorems.hex_cf.hex_06.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isOpen_ball
import Theorems.hex_c9.hex_8c.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_add_mem_ball
import Theorems.hex_a6.hex_85.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_ball_mono
import Theorems.hex_dd.hex_d5.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_q_ne_zero
import Theorems.hex_64.hex_86.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_q_pow_anti
import Theorems.hex_0b.hex_04.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isClosed_nilpotent
import Theorems.hex_67.hex_69.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_isClosed_subalgebra
import Theorems.hex_56.hex_7a.Thm_PositivityTheory_RgUd_T_Nil_Orb_Ozn_eq_zero_of_mem_of_isNilpotent
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix ValuativeRel Topology Filter Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Ozn
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Orb.Ozn
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (hZ : CR Z) : ∃ J : ℕ,
    ∀ s ∈ (Z : Set (Matrix (Fin n) (Fin n) k)), s ∈ ball n 1 → s ∉ ball n (valuation k (ϖ k)) →
      ∀ w ∈ ball n (valuation k (ϖ k) ^ J), ¬ IsNilpotent (s + w) := by
  set S : Set (Matrix (Fin n) (Fin n) k) := (Z : Set _) ∩ ball n 1 ∩ (ball n (valuation k (ϖ k)))ᶜ with hS
  have hSc : IsCompact S :=
    (isCompact_ball 1).inter_left (isClosed_subalgebra Z) |>.inter_right (isOpen_ball q_ne_zero).isClosed_compl
  have hloc : ∀ s ∈ S, ∃ J : ℕ, ∀ w ∈ ball n (valuation k (ϖ k) ^ J), ¬ IsNilpotent (s + w) := by
    intro s hs
    have hsN : ¬ IsNilpotent s := fun h =>
      hs.2 (by rw [eq_zero_of_mem_of_isNilpotent hZ hs.1.1 h]; exact fun i j => by simp)
    by_contra hcon
    push_neg at hcon
    let C : ℕ → Set (Matrix (Fin n) (Fin n) k) := fun J =>
      {M | M - s ∈ ball n (valuation k (ϖ k) ^ J)} ∩ {M | IsNilpotent M}
    have hCc : ∀ J, IsClosed (C J) := fun J =>
      ((isCompact_ball _).isClosed.preimage (continuous_id.sub continuous_const)).inter isClosed_nilpotent
    have hC0 : IsCompact (C 0) := by
      have h1 : IsCompact ((fun w => w + s) '' ball n (valuation k (ϖ k) ^ 0)) :=
        (isCompact_ball _).image (continuous_id.add continuous_const)
      refine h1.of_isClosed_subset (hCc 0) fun M hM => ⟨M - s, hM.1, by simp⟩
    have hCd : ∀ J, C (J + 1) ⊆ C J := fun J M hM =>
      ⟨ball_mono (q_pow_anti (Nat.le_succ J)) hM.1, hM.2⟩
    have hCn : ∀ J, (C J).Nonempty := fun J => by
      obtain ⟨w, hw, hnil⟩ := hcon J
      exact ⟨s + w, by simpa using hw, hnil⟩
    obtain ⟨M, hM⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCd hCn hC0 hCc
    have hMs : M - s = 0 := by
      ext i j
      exact eq_zero_of_forall_valuation_le k fun J => (Set.mem_iInter.1 hM J).1 i j
    have hMeq : M = s := sub_eq_zero.1 hMs
    exact hsN (hMeq ▸ (Set.mem_iInter.1 hM 0).2)
  choose! Js hJs using hloc
  have hopen : ∀ s ∈ S, IsOpen ((fun w => s + w) '' ball n (valuation k (ϖ k) ^ Js s)) := fun s _ =>
    (Homeomorph.addLeft s).isOpenMap _ (isOpen_ball (pow_ne_zero _ q_ne_zero))
  obtain ⟨t, ht⟩ := hSc.elim_nhds_subcover' (fun s hs => (fun w => s + w) '' ball n (valuation k (ϖ k) ^ Js s))
    fun s hs => (hopen s hs).mem_nhds ⟨0, fun i j => by simp, by simp⟩
  refine ⟨t.sup (fun s : S => Js s), fun s hsZ hs1 hsq w hw hnil => ?_⟩
  have hsS : s ∈ S := ⟨⟨hsZ, hs1⟩, hsq⟩
  obtain ⟨⟨s', hs'⟩, hmem, hss'⟩ := Set.mem_iUnion₂.1 (ht hsS)
  obtain ⟨u, hu, rfl⟩ := hss'
  have hw' : w ∈ ball n (valuation k (ϖ k) ^ Js s') :=
    ball_mono (q_pow_anti (Finset.le_sup (f := fun s : S => Js s) hmem)) hw
  exact hJs s' hs' (u + w) (add_mem_ball hu hw') (by simpa [add_assoc] using hnil)
end PositivityTheory.RgUd.T.Nil.Orb.Ozn
