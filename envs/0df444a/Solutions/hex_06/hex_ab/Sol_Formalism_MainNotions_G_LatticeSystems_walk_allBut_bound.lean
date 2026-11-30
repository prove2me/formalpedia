-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.walk_allBut_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:46.358128+00:00
-- url     : https://prove2.me/submissions/f1ecd67a-d26f-4bfc-ba3e-0d677ef78cbe

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_23.hex_da.Thm_Formalism_MainNotions_G_LatticeSystems_pr_le
import Theorems.hex_ed.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_extS_update
import Theorems.hex_bb.hex_20.Thm_Formalism_MainNotions_G_LatticeSystems_extS_base
import Theorems.hex_7f.hex_97.Thm_Formalism_MainNotions_G_LatticeSystems_extS_positionAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_cd.hex_7f.Thm_Formalism_G0_Top_walkSharp
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
    (hcomm : ∀ (u v : Fin G.P.nV) (F : G.Fn), G.yv u (G.yv v F) = G.yv v (G.yv u F))
    {V : ℕ} (e : Fin V ↪ Fin G.P.nV) (t Sv : Fin G.P.nV → ℕ) (Dd S m : ℕ) (κ : Fin G.P.nV → ℝ)
    (hw : G.P.w ^ 2 = (p : G.O)) (hm : 1 ≤ m) (hS : ∀ v ∈ Finset.univ.map e, Sv v ≤ S)
    (hR : RestWalk G (Finset.univ.map e) t Dd κ) (β : ℕ) :
    AllButLE (p : G.O) G.Mna (prodIdeal G (Finset.univ.map e) m Sv G.Mna)
      ⌊(G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn (Finset.univ.map e) κ (β + 1)⌋₊
      (tau (Finset.univ.map e) m Dd t + β * S) := by
  classical
  obtain ⟨L, hL0, h1, h2, h3, h4, h5, h6⟩ := hR
  have he : ∀ i, e i ∈ Finset.univ.map e := fun i => Finset.mem_map_of_mem e (Finset.mem_univ i)
  have h6' : ∀ B : Finset (Fin V), ∃ C : Finset G.Fn, B.Nonempty →
      ((↑C : Set G.Fn) ⊆ L (vertexLabel (B.map e)) ∧
        (C.card : ℝ) ≤ (∏ v ∈ B.map e, κ v) * (G.dna : ℝ) ∧
        ∀ x ∈ L (vertexLabel (B.map e)), (p : G.O) ^ (Dd + 1) • x ∈
          (⨆ v ∈ B.map e, Submodule.span G.O
            (G.yv v '' (L (Function.update (vertexLabel (B.map e)) v Slot.ball) : Set G.Fn))) ⊔
            Submodule.span G.O (↑C : Set G.Fn)) := by
    intro B
    by_cases hB : B.Nonempty
    · obtain ⟨C, hC⟩ := h6 (B.map e) (Finset.map_subset_map.2 (Finset.subset_univ _)) (hB.map)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨∅, fun h => absurd h hB⟩
  choose C hC using h6'
  have W := (Top.walkSharp V G.P.w (fun σ => L (extS e σ)) (fun i => y (e i)) m β (2 * (Dd + 1)) (2 * S)
    (fun i => t (e i)) (fun i => t (e i)) (fun i => 2 * t (e i)) (fun i => 2 * Sv (e i))
    (fun B => (C B).card) C hm
    (fun i j => by
      apply LinearMap.ext
      intro F
      simp only [Module.End.mul_apply, hy]
      exact hcomm _ _ _)
    (fun σ i => by simp only [extS_update]; exact h1 _ _ (he i))
    (fun σ i => by simp only [extS_update]; exact h2 _ _ (he i))
    (fun σ i => by simp only [extS_update]; exact h3 _ _ (he i))
    (fun σ i => by simp only [extS_update]; exact h4 _ _ (he i))
    (fun σ i => by
      simp only [extS_update]
      intro x hx
      rw [two_mul, pow_add, mul_smul]
      exact h4 _ _ (he i) _ (h3 _ _ (he i) _ hx))
    (fun σ i => by
      simp only [extS_update, hy]
      exact h5 _ _ (he i))
    (fun B hB => by
      have hBn : B.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨c1, c2, c3⟩ := hC B hBn
      simp only [extS_update, extS_positionAt]
      refine ⟨c1, le_rfl, fun x hx => ?_⟩
      rw [pow_mul, hw]
      refine SetLike.le_def.1 (sup_le_sup_right ?_ _) (c3 x hx)
      refine iSup₂_le fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨z, hz, hy _ _⟩))
    (fun i => Nat.mul_le_mul_left 2 (hS _ (he i)))).1
  simp only [extS_base, hL0] at W
  obtain ⟨Cc, hCM, hcard, hx⟩ := W
  refine ⟨Cc, hCM, Nat.le_floor ?_, fun x hxM => ?_⟩
  · calc (Cc.card : ℝ)
        ≤ ((∑ B ∈ (Finset.univ : Finset (Fin V)).powersetCard (β + 1),
            m ^ (β + 1) * (C B).card : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ B ∈ (Finset.univ : Finset (Fin V)).powersetCard (β + 1),
            (m : ℝ) ^ (β + 1) * ((∏ v ∈ B.map e, κ v) * (G.dna : ℝ)) := by
          push_cast
          apply Finset.sum_le_sum
          intro B hB
          have hBn : B.Nonempty := by
            rw [← Finset.card_pos, (Finset.mem_powersetCard.1 hB).2]; omega
          exact mul_le_mul_of_nonneg_left (hC B hBn).2.1 (by positivity)
      _ = (G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn (Finset.univ.map e) κ (β + 1) := by
          unfold esymmOn
          rw [Finset.powersetCard_map, Finset.sum_map, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B _
          show _ = _ * _ * ∏ v ∈ B.map e, κ v
          ring
  · have hexp : ∑ i, (t (e i) + t (e i) + (m - 1) * (2 * t (e i)) + m * (2 * (Dd + 1))) + β * (2 * S) =
        2 * (tau (Finset.univ.map e) m Dd t + β * S) := by
      unfold tau
      rw [Finset.sum_map]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hs : ∑ i, (t (e i) + t (e i) + k * (2 * t (e i)) + (k + 1) * (2 * (Dd + 1))) =
          2 * ∑ i, (k + 1) * (t (e i) + Dd + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs]
      ring
    have h7 := hx x hxM
    rw [hexp, pow_mul, hw] at h7
    exact SetLike.le_def.1 (sup_le_sup_right (pr_le G y hy e hcomm m Sv G.P.w 2 hw G.Mna) _) h7
end Formalism.MainNotions.G.LatticeSystems
