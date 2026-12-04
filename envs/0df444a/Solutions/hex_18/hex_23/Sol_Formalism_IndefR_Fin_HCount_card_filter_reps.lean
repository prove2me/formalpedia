-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.card_filter_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:59.173538+00:00
-- url     : https://prove2.me/submissions/dc3a66fc-295b-4e19-8d25-47f10e9aa81c

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_21.hex_a4.Thm_Formalism_IndefR_Fin_HCount_rank_red
import Theorems.hex_07.hex_af.Thm_Formalism_IndefR_Fin_HCount_inv_mul_mem_GLint
import Theorems.hex_55.hex_38.Thm_Formalism_IndefR_Fin_HCount_IsType_mul_GLint
import Theorems.hex_df.hex_51.Thm_Formalism_IndefR_Fin_HCount_range_redM_mul_GLint
import Theorems.hex_3e.hex_89.Thm_Formalism_IndefR_Fin_HCount_exists_GLint_map
import Theorems.hex_c1.hex_7f.Thm_Formalism_IndefR_Fin_HCount_isType_dgl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
variable [IsDiscreteValuationRing O]
open Classical
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {n e : ℕ} {γ : GL (Fin n) L} (hγ : IsType O ϖ e γ)
    {R : Finset (GL (Fin n) L)} (hR : IsReps (Formalism.UG.GLint (Fin n) O) γ R)
    (P : Submodule (IsLocalRing.ResidueField O) (Fin n → IsLocalRing.ResidueField O) → Prop) :
    (R.filter fun h : GL (Fin n) L => P (LinearMap.range (redM O (h : Matrix (Fin n) (Fin n) L)).mulVecLin)).card =
      Nat.card {U : Submodule (IsLocalRing.ResidueField O) (Fin n → IsLocalRing.ResidueField O) //
        finrank (IsLocalRing.ResidueField O) U = n - e ∧ P U} := by
  set K := Formalism.UG.GLint (Fin n) O
  have htype : ∀ h ∈ R, IsType O ϖ e h := by
    intro h hh
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hR.1 h hh
    exact hγ.mul_GLint O hk₁ hk₂
  have hrank : ∀ h ∈ R, finrank (IsLocalRing.ResidueField O)
      (LinearMap.range (redM O (h : Matrix (Fin n) (Fin n) L)).mulVecLin) = n - e := by
    intro h hh
    obtain ⟨u, hu, hd⟩ := (htype h hh).det
    have := (rank_red O hϖ (htype h hh).int (htype h hh).intInv hu hd).2
    rw [Fintype.card_fin] at this
    exact this
  have he : e ≤ n := by
    obtain ⟨u, hu, hd⟩ := hγ.det
    have := (rank_red O hϖ hγ.int hγ.intInv hu hd).1
    rwa [Fintype.card_fin] at this
  have hne := coe_unif_ne_zero O hϖ
  set γ0 := dgl hne n e
  have h0 := isType_dgl O hϖ he
  have hr0 : finrank (IsLocalRing.ResidueField O)
      (LinearMap.range (redM O (γ0 : Matrix (Fin n) (Fin n) L)).mulVecLin) = n - e := by
    obtain ⟨u, hu, hd⟩ := h0.det
    have := (rank_red O hϖ h0.int h0.intInv hu hd).2
    rw [Fintype.card_fin] at this
    exact this
  have hrγ : finrank (IsLocalRing.ResidueField O)
      (LinearMap.range (redM O (γ : Matrix (Fin n) (Fin n) L)).mulVecLin) = n - e := by
    obtain ⟨u, hu, hd⟩ := hγ.det
    have := (rank_red O hϖ hγ.int hγ.intInv hu hd).2
    rw [Fintype.card_fin] at this
    exact this

  obtain ⟨g, hg, hgr⟩ := exists_GLint_map O h0.int _ (hr0.trans hrγ.symm)
  have hg0 : IsType O ϖ e (g * γ0) := by
    have := h0.mul_GLint O hg K.one_mem
    simpa using this
  have hk : (g * γ0)⁻¹ * γ ∈ K := by
    refine inv_mul_mem_GLint O hϖ hg0.int hg0.intInv hγ.int hγ.intInv ?_
    rw [Units.val_mul]; exact hgr

  let f : {h // h ∈ R.filter fun h : GL (Fin n) L => P (LinearMap.range (redM O (h : Matrix (Fin n) (Fin n) L)).mulVecLin)} →
      {U : Submodule (IsLocalRing.ResidueField O) (Fin n → IsLocalRing.ResidueField O) //
        finrank (IsLocalRing.ResidueField O) U = n - e ∧ P U} := fun h =>
    ⟨LinearMap.range (redM O (h.1 : Matrix (Fin n) (Fin n) L)).mulVecLin,
      hrank h.1 (Finset.mem_filter.1 h.2).1, (Finset.mem_filter.1 h.2).2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨h, hh⟩ ⟨h', hh'⟩ heq
      have hmem := (Finset.mem_filter.1 hh).1
      have hmem' := (Finset.mem_filter.1 hh').1
      have heq' : LinearMap.range (redM O (h : Matrix (Fin n) (Fin n) L)).mulVecLin =
          LinearMap.range (redM O (h' : Matrix (Fin n) (Fin n) L)).mulVecLin := congrArg Subtype.val heq
      have hk' : h⁻¹ * h' ∈ K := inv_mul_mem_GLint O hϖ (htype h hmem).int (htype h hmem).intInv
        (htype h' hmem').int (htype h' hmem').intInv heq'
      have hu := hR.2 h' (hR.1 h' hmem')
      have : h = h' := hu.unique ⟨hmem, hk'⟩ ⟨hmem', by simpa using K.one_mem⟩
      exact Subtype.ext this
    · rintro ⟨U, hU, hP⟩
      obtain ⟨g', hg', hg'r⟩ := exists_GLint_map O h0.int U (hr0.trans hU.symm)

      have hx : ∃ k₁ ∈ K, ∃ k₂ ∈ K, g' * γ0 = k₁ * γ * k₂ := by
        refine ⟨g' * g⁻¹, K.mul_mem hg' (K.inv_mem hg), ((g * γ0)⁻¹ * γ)⁻¹, K.inv_mem hk, ?_⟩
        group
      obtain ⟨h, ⟨hh, hhx⟩, -⟩ := hR.2 _ hx
      have hrange : LinearMap.range (redM O (h : Matrix (Fin n) (Fin n) L)).mulVecLin = U := by
        have e1 : g' * γ0 = h * (h⁻¹ * (g' * γ0)) := by group
        rw [← hg'r, ← Units.val_mul, e1, Units.val_mul]
        exact (range_redM_mul_GLint O (htype h hh).int hhx).symm
      refine ⟨⟨h, Finset.mem_filter.2 ⟨hh, ?_⟩⟩, ?_⟩
      · rw [hrange]; exact hP
      · exact Subtype.ext hrange
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_eq_of_bijective f hf
end Formalism.IndefR.Fin.HCount
