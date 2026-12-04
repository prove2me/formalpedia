-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.gam_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:37:30.045977+00:00
-- url     : https://prove2.me/submissions/37ba7e2c-6ff5-4796-9216-bf2e8efc3ed6

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Theorems.hex_49.hex_93.Thm_GlobalTheory_CompanionTheory_SignChain_sum_toggle_eq_zero
import Theorems.hex_01.hex_8f.Thm_GlobalTheory_CompanionTheory_SignChain_sdot_update
import Theorems.hex_eb.hex_f5.Thm_GlobalTheory_CompanionTheory_SignChain_sdot_zero
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_SignChain_tg_congr
import Theorems.hex_c2.hex_2e.Thm_GlobalTheory_CompanionTheory_SignChain_neg_ne_self
import Theorems.hex_4c.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_SignChain_neg_ne_zero__123e807fa262
import Theorems.hex_09.hex_0a.Thm_GlobalTheory_CompanionTheory_SignChain_tg_spec_neg
import Theorems.hex_9e.hex_3f.Thm_GlobalTheory_CompanionTheory_SignChain_tg_spec_pos
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution (y : (Fin m → SignType) → ℝ) (M : ℝ) (a : Fin m → ℝ) (hy : ∀ e, |y e| ≤ M)
    (i : Fin m) (hi' : 2 * M < |a i|) : gam y a = 0 := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy 0)
  obtain ⟨ε, hε, hp, hn⟩ : ∃ ε : SignType, ε ≠ 0 ∧ (ε : ℝ) * a i = |a i| ∧
      ((-ε : SignType) : ℝ) * a i = -|a i| := by
    rcases lt_trichotomy (a i) 0 with h | h | h
    · exact ⟨-1, by decide, by simp [abs_of_neg h], by simp [abs_of_neg h]⟩
    · rw [h] at hi'; simp at hi'; linarith
    · exact ⟨1, by decide, by simp [abs_of_pos h], by simp [abs_of_pos h]⟩
  have hb := fun e => abs_le.mp (hy e)

  have era : ∀ e : Fin m → SignType, e i = -ε → y e < sdot e a →
      y (Function.update e i 0) < sdot (Function.update e i 0) a := by
    intro e he hv
    rw [sdot_update, he, hn]
    have h1 := hb e
    have h2 := hb (Function.update e i 0)
    simp only [SignType.coe_zero, zero_mul]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have era0 : ∀ e : Fin m → SignType, e i = -ε → y e < sdot e a → Function.update e i 0 ≠ 0 := by
    intro e he hv h0
    have h1 := sdot_update e a i 0
    rw [h0, sdot_zero, he, hn] at h1
    simp only [SignType.coe_zero, zero_mul] at h1
    have h2 := hb e
    linarith [h2.1, h2.2]
  have up : ∀ e : Fin m → SignType, e i = 0 → (e = 0 ∨ y e < sdot e a) →
      y (Function.update e i ε) < sdot (Function.update e i ε) a := by
    intro e he hv
    rw [sdot_update, he, hp]
    simp only [SignType.coe_zero, zero_mul]
    have h2 := hb (Function.update e i ε)
    rcases hv with h | h
    · subst h; rw [sdot_zero]; linarith [h2.1, h2.2]
    · have h1 := hb e
      linarith [h1.1, h1.2, h2.1, h2.2]
  have up0 : ∀ e : Fin m → SignType, Function.update e i ε ≠ 0 := by
    intro e h0
    have := congrFun h0 i
    rw [Function.update_self] at this
    exact hε this
  let T : Finset (Finset (Fin m → SignType)) :=
    ((Finset.univ : Finset (Finset (Fin m → SignType))).filter
      (fun s : Finset (Fin m → SignType) =>
        0 ∉ s ∧ IsChain SLe (↑s : Set (Fin m → SignType)) ∧ True)).filter
      fun s => ∀ e ∈ s, y e < sdot e a
  have memT : ∀ c, c ∈ T ↔ (0 ∉ c ∧ IsChain SLe (↑c : Set (Fin m → SignType))) ∧
      ∀ e ∈ c, y e < sdot e a := by
    intro c; simp [T]
  have hgam : gam y a = ∑ c ∈ T, (-1 : ℝ) ^ c.card := by
    simp only [T]
    rw [Finset.sum_filter]
    unfold gam gamOn
    refine Finset.sum_congr (by ext s; simp) fun c _ => ?_
    rw [Finset.prod_ite_zero]
    by_cases h : ∀ e ∈ c, y e < sdot e a
    · simp [h]
    · simp [h]

  have key : ∀ c ∈ T, tg ε i c ≠ 0 ∧ y (tg ε i c) < sdot (tg ε i c) a ∧ tg ε i c i ≠ -ε ∧
      (¬ (c.filter fun e => e i = -ε).Nonempty → tg ε i c i ≠ 0) ∧
      ∀ x ∈ c, SLe (tg ε i c) x ∨ SLe x (tg ε i c) := by
    intro c hc
    obtain ⟨⟨h0, hch⟩, hv⟩ := (memT c).mp hc
    by_cases hN : (c.filter fun e => e i = -ε).Nonempty
    · obtain ⟨e, hec, hei, ht, hcmp⟩ := tg_spec_neg hε hch hN
      refine ⟨?_, ?_, ?_, fun h => absurd hN h, hcmp⟩
      · rw [ht]; exact era0 e hei (hv e hec)
      · rw [ht]; exact era e hei (hv e hec)
      · rw [ht, Function.update_self]; exact (neg_ne_zero' hε).symm
    · obtain ⟨e, hec, hei, ht, hcmp⟩ := tg_spec_pos hε hch hN
      refine ⟨?_, ?_, ?_, fun _ => ?_, hcmp⟩
      · rw [ht]; exact up0 e
      · rw [ht]; exact up e hei (hec.imp id (hv e))
      · rw [ht, Function.update_self]; exact neg_ne_self hε
      · rw [ht, Function.update_self]; exact hε
  rw [hgam]
  refine sum_toggle_eq_zero T (tg ε i) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hne, hvt, -, -, hcmp⟩ := key c hc
    obtain ⟨⟨h0, hch⟩, hv⟩ := (memT c).mp hc
    refine (memT _).mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hne h.symm
      · exact h0 h
    · rw [Finset.coe_insert]
      exact hch.insert fun b hb _ => hcmp b (Finset.mem_coe.mp hb)
    · intro e he
      rcases Finset.mem_insert.mp he with h | h
      · rw [h]; exact hvt
      · exact hv e h
  · intro c hc
    obtain ⟨⟨h0, hch⟩, hv⟩ := (memT c).mp hc
    refine (memT _).mpr ⟨⟨fun h => h0 (Finset.mem_of_mem_erase h), ?_⟩,
      fun e he => hv e (Finset.mem_of_mem_erase he)⟩
    exact hch.mono (by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
  · intro c hc
    obtain ⟨-, -, hneg, hzero, -⟩ := key c hc
    refine (tg_congr ε i ?_ ?_).symm.symm
    · rw [Finset.filter_insert, if_neg hneg]
    · intro hN
      rw [Finset.filter_insert, if_neg hneg] at hN
      rw [Finset.filter_insert, if_neg (hzero hN)]
  · intro c hc
    obtain ⟨-, -, hneg, hzero, -⟩ := key c hc
    have hf : ∀ (p : (Fin m → SignType) → Prop) [DecidablePred p], ¬ p (tg ε i c) →
        (c.erase (tg ε i c)).filter p = c.filter p := by
      intro p _ hp
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp [hp]
    refine tg_congr ε i ?_ ?_
    · exact hf _ hneg
    · intro hN
      rw [hf _ hneg] at hN
      exact hf _ (hzero hN)
end GlobalTheory.CompanionTheory.SignChain
