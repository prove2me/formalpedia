-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.typical_path_orders_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:52.518515+00:00
-- url     : https://prove2.me/submissions/5091f83a-845f-4861-b6f8-95bc43359539

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Theorems.hex_73.hex_05.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_sum_shift_le
import Theorems.hex_4e.hex_87.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_int_pos_neg
import Theorems.hex_84.hex_be.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_posS_split
import Theorems.hex_a6.hex_a0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_negS_split
import Theorems.hex_41.hex_4b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_nu_last_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_mu_nonneg
import Theorems.hex_52.hex_42.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_step_cov
import Theorems.hex_a9.hex_f5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_step_vec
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution : TypicalPathOrdersSmall := by
  intro N n0 r K _ _ LL B od bb a La p H μ hμ hTyp i hi
  obtain ⟨dd, hP⟩ := hμ
  obtain ⟨P, rfl⟩ := hP.path
  have hr := H.r1
  have hK := H.N_add_r_le_K
  have F1 : ∀ (s : Fin (N + 1)) (m : Fin (r + K)), m.val ≤ r → 0 ≤ P.mu s m := by
    intro s m hm
    exact mu_nonneg P s.val s.2 m (by have := s.2; omega)
  obtain ⟨hT1, hT2, hT3⟩ := hTyp i
  refine ⟨hT3 hi, ?_, ?_⟩
  · intro hv
    have hstep := step_vec P i hv
    have hX := hT2 hv hi

    have hneg : ∀ s : Fin (N + 1), negS (P.mu s) = ∑ c : Fin K, max (-tanPart P.mu s c) 0 := by
      intro s
      rw [negS_split]
      have : ∑ c : Fin r, max (-P.mu s (Fin.castAdd K c)) 0 = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have := F1 s (Fin.castAdd K c) (by simp)
        exact max_eq_right (by linarith)
      rw [this, zero_add]; rfl
    have hshift : ∑ c : Fin K, max (tanPart P.mu i.succ c) 0 ≤
        max (tanPart P.mu i.succ 0) 0 + ∑ c : Fin K, max (tanPart P.mu i.castSucc c) 0 := by
      refine sum_shift_le K (fun c => max (tanPart P.mu i.succ c) 0) (fun c => max (tanPart P.mu i.castSucc c) 0)
        (fun c => le_max_right _ _) ?_
      intro c h
      refine max_le_max ?_ le_rfl
      have := hstep.2.1 (Fin.natAdd r c) (by simp; omega)
      exact this
    have hfirst : tanPart P.mu i.succ 0 ≤ plPart P.mu i.castSucc (lastIdx r) := by
      have := hstep.2.1 (Fin.castAdd K (lastIdx r)) (by simp [lastIdx]; omega)
      have he : (⟨(Fin.castAdd K (lastIdx r)).val + 1, by simp [lastIdx]; omega⟩ : Fin (r + K)) =
          Fin.natAdd r (0 : Fin K) := by
        apply Fin.ext; simp [lastIdx]; omega
      rw [he] at this
      exact this
    have hnn : 0 ≤ plPart P.mu i.castSucc (lastIdx r) := F1 _ _ (by simp [lastIdx])
    have hsum : ∑ c, (tanPart P.mu i.succ c - tanPart P.mu i.castSucc c) =
        (∑ c : Fin K, max (tanPart P.mu i.succ c) 0 - ∑ c : Fin K, max (tanPart P.mu i.castSucc c) 0) +
        (negS (P.mu i.castSucc) - negS (P.mu i.succ)) := by
      rw [hneg, hneg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 := int_pos_neg (tanPart P.mu i.succ c)
      have h2 := int_pos_neg (tanPart P.mu i.castSucc c)
      linarith
    have hle : ∑ c, (tanPart P.mu i.succ c - tanPart P.mu i.castSucc c) ≤
        plPart P.mu i.castSucc (lastIdx r) + (negS (P.mu i.castSucc) - negS (P.mu i.succ)) := by
      rw [hsum]
      have : max (tanPart P.mu i.succ 0) 0 ≤ plPart P.mu i.castSucc (lastIdx r) := max_le hfirst hnn
      linarith
    have hle' : ((∑ c, (tanPart P.mu i.succ c - tanPart P.mu i.castSucc c) : ℤ) : ℝ) ≤
        ((plPart P.mu i.castSucc (lastIdx r) : ℤ) : ℝ) + ((negS (P.mu i.castSucc) - negS (P.mu i.succ) : ℤ) : ℝ) := by
      exact_mod_cast hle
    have hnu := nu_last_le H P hP.degs i hi
    linarith
  · intro hv
    have hstep := step_cov P i hv
    have hX := hT1 hv
    have hpos : ∀ s : Fin (N + 1), posS (P.mu s) = ∑ c : Fin r, plPart P.mu s c +
        ∑ c : Fin K, max (tanPart P.mu s c) 0 := by
      intro s
      rw [posS_split]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      exact max_eq_left (F1 s (Fin.castAdd K c) (by simp))
    have hmono : ∑ c : Fin K, max (tanPart P.mu i.succ c) 0 ≤ ∑ c : Fin K, max (tanPart P.mu i.castSucc c) 0 :=
      Finset.sum_le_sum fun c _ => max_le_max (hstep.1 (Fin.natAdd r c)) le_rfl
    have hle : ∑ c, (plPart P.mu i.castSucc c - plPart P.mu i.succ c) ≤
        posS (P.mu i.castSucc) - posS (P.mu i.succ) := by
      rw [hpos, hpos, Finset.sum_sub_distrib]
      linarith
    have hle' : ((∑ c, (plPart P.mu i.castSucc c - plPart P.mu i.succ c) : ℤ) : ℝ) ≤
        ((posS (P.mu i.castSucc) - posS (P.mu i.succ) : ℤ) : ℝ) := by exact_mod_cast hle
    linarith
end Formalism.MainNotions.SelectionLemmas.Pf.T
