-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wtBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:07:58.123752+00:00
-- url     : https://prove2.me/submissions/79377c40-8acc-4420-b968-3c637bbfd871

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Theorems.hex_8c.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_shape
import Theorems.hex_67.hex_da.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_follow
import Theorems.hex_93.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_last
import Theorems.hex_ac.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_sdXi_mono
import Theorems.hex_4b.hex_19.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_sdXi_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1f.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_inter_anti
import Theorems.hex_2f.hex_d4.Thm_Formalism_MainNotions_ColumnSystems_Pf_sdXi_zero
import Theorems.hex_19.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_wdimUp_of
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) : WtBoundAt := by
  intro s r _ A Ai Ci mu lam hr hP
  have hanti : Antitone lam := inter_anti hP.2
  have hup := wdimUp_of hCD r lam hanti
  refine le_trans hup ?_
  obtain ⟨q1, q2, q3⟩ := wb_shape hP hr s le_rfl

  have hI := hP.2
  have lo : ∀ t (ht : t < r), wbK mu (2 * s + 1) t ≤ lam ⟨t, ht⟩ := fun t ht => by
    rw [wb_last t ht]; exact (hI ⟨t, ht⟩).1
  have hi : ∀ t (ht : t + 1 < r), lam ⟨t + 1, ht⟩ ≤ wbK mu (2 * s + 1) t := fun t ht => by
    rw [wb_last t (by omega)]; exact (hI ⟨t + 1, ht⟩).2

  let g : ℕ → ℚ := fun t =>
    if t = 0 then (sdXi r (lam ⟨0, by omega⟩).toNat : ℚ)
    else if t ≤ s then (sdXi r (pairRho mu (s - t)).toNat : ℚ)
    else if t + s < r then 1
    else (sdXi r (pairN (s := s) lam (t - (r - s))).toNat : ℚ)
  have hle : ∀ t : Fin r, (sdXi r (lam t).natAbs : ℚ) ≤ g t := by
    intro ⟨t, ht⟩
    simp only [g]
    by_cases h0 : t = 0
    · subst h0
      rw [if_pos rfl]
      have : 0 ≤ lam ⟨0, ht⟩ := le_trans (by
        rcases Nat.eq_zero_or_pos s with hs | hs
        · exact le_of_eq (q2 0 (by omega) (by omega)).symm
        · exact q1 0 hs) (lo 0 ht)
      apply le_of_eq; congr 2; omega
    rw [if_neg h0]
    by_cases h1 : t ≤ s
    · rw [if_pos h1]
      have hnn : 0 ≤ lam ⟨t, ht⟩ := le_trans (by
        rcases Nat.lt_or_ge t s with hs | hs
        · exact q1 t hs
        · exact le_of_eq (q2 t hs (by omega)).symm) (lo t ht)
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hf := wb_follow hP (s - (t' + 1)) (s - 1) (by omega) (by omega) (by omega)
      have e1 : 2 * (s - 1) + 3 = 2 * s + 1 := by omega
      have e2 : s - 1 - (s - (t' + 1)) = t' := by omega
      rw [e1, e2] at hf
      have hl := le_trans (hi t' ht) hf
      have hrho : pairRho mu (s - (t' + 1)) = wbK mu (2 * (s - (t' + 1)) + 2) 0 := by
        unfold pairRho wbK finPos
        rw [dif_pos ⟨by omega, by omega⟩]
        congr 1
        · apply Fin.ext; simp only; omega
      rw [hrho]
      apply wb_sdXi_mono
      omega
    · rw [if_neg h1]
      by_cases h2 : t + s < r
      · rw [if_pos h2]
        have hz : lam ⟨t, ht⟩ = 0 := by
          apply le_antisymm
          · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
            exact le_trans (hi t' ht) (le_of_eq (q2 t' (by omega) (by omega)))
          · exact le_trans (le_of_eq (q2 t (by omega) h2).symm) (lo t ht)
        rw [hz]; simp [sdXi_zero]
      · rw [if_neg h2]
        have hnp : lam ⟨t, ht⟩ ≤ 0 := by
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          refine le_trans (hi t' ht) ?_
          by_cases h3 : r ≤ t' + s
          · exact q3 t' h3
          · exact le_of_eq (q2 t' (by omega) (by omega))
        have hN : pairN (s := s) lam (t - (r - s)) = -lam ⟨t, ht⟩ := by
          unfold pairN
          rw [dif_pos (by omega)]
          congr 2
          apply Fin.ext; simp only; omega
        rw [hN]
        apply le_of_eq; congr 2; omega
  have hprod : ∏ t : Fin r, (sdXi r (lam t).natAbs : ℚ) ≤ ∏ t : Fin r, g t :=
    Finset.prod_le_prod (fun t _ => wb_sdXi_nonneg _ _) (fun t _ => hle t)
  refine le_trans hprod (le_of_eq ?_)
  rw [Fin.prod_univ_eq_prod_range (fun t => g t) r]
  have hsplit1 : Finset.range r = Finset.range 1 ∪ Finset.Ico 1 r := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [← Finset.prod_range_mul_prod_Ico _ (show 1 ≤ r by omega), Finset.prod_range_one,
    ← Finset.prod_Ico_consecutive _ (show 1 ≤ s + 1 by omega) (show s + 1 ≤ r by omega),
    ← Finset.prod_Ico_consecutive _ (show s + 1 ≤ r - s by omega) (show r - s ≤ r by omega)]
  have a0 : g 0 = (sdXi r (lam 0).toNat : ℚ) := by simp only [g, if_pos rfl]; rfl
  have a1 : ∏ t ∈ Finset.Ico 1 (s + 1), g t = ∏ i : Fin s, (sdXi r (pairRho mu i).toNat : ℚ) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← Finset.prod_range_reflect,
      ← Fin.prod_univ_eq_prod_range (fun i => g (1 + (s - 1 - i))) s]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.2
    simp only [g]
    rw [if_neg (by omega), if_pos (by omega), show s - (1 + (s - 1 - (i : ℕ))) = (i : ℕ) by omega]
  have a2 : ∏ t ∈ Finset.Ico (s + 1) (r - s), g t = 1 := by
    refine Finset.prod_eq_one fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    simp only [g]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have a3 : ∏ t ∈ Finset.Ico (r - s) r, g t = ∏ i : Fin s, (sdXi r (pairN (s := s) lam i).toNat : ℚ) := by
    rw [Finset.prod_Ico_eq_prod_range, show r - (r - s) = s by omega,
      ← Fin.prod_univ_eq_prod_range (fun i => g (r - s + i)) s]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.2
    simp only [g]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show r - s + (i : ℕ) - (r - s) = (i : ℕ) by omega]
  rw [a0, a1, a2, a3, one_mul, mul_assoc]
end Formalism.MainNotions.ColumnSystems.Pf
