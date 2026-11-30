-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_bad_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:33.042221+00:00
-- url     : https://prove2.me/submissions/19849319-4607-445b-846e-3e14ee210084

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
import Theorems.hex_6c.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_pr_ne
import Theorems.hex_46.hex_f3.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_self
import Theorems.hex_a9.hex_55.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_pr
import Theorems.hex_f0.hex_34.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_other
import Theorems.hex_86.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_rho
import Theorems.hex_d8.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_alt_swap
import Theorems.hex_a0.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_alt_zero
import Theorems.hex_3d.hex_7b.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_mem_S
import Theorems.hex_a2.hex_20.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_sum
import Theorems.hex_ac.hex_13.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_sw
import Theorems.hex_3b.hex_18.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_mem_B
import Theorems.hex_f2.hex_48.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_B_sw
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Classical
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (n b : ℕ) (lam : Fin n → ℕ) (hlam : Antitone lam) :
    ∑ mu ∈ (pie_S lam b).filter (fun mu => (pie_B lam mu).Nonempty), alt n (mu + rhoN n) = 0 := by
  have key : ∀ mu : Fin n → ℕ, (∀ j, lam j ≤ mu j) → (pie_B lam mu).Nonempty →
      ∃ j : Fin n, 0 < j.val ∧ 1 ≤ mu j ∧ pie_g lam mu = pie_sw mu j ∧ (∀ k, lam k ≤ pie_sw mu j k) ∧
        ∃ h' : (pie_B lam (pie_sw mu j)).Nonempty, (pie_B lam (pie_sw mu j)).max' h' = j := by
    intro mu hle hB
    obtain ⟨j, hjdef⟩ : ∃ j, (pie_B lam mu).max' hB = j := ⟨_, rfl⟩
    have hjB : j ∈ pie_B lam mu := by
      rw [← hjdef]
      exact Finset.max'_mem _ _
    have hmax : ∀ k ∈ pie_B lam mu, k ≤ j := fun k hk => by
      rw [← hjdef]
      exact Finset.le_max' _ k hk
    have hj := pie_mem_B.1 hjB
    have hj2 := hj.2
    have hprj : pie_pr j ≤ j := by
      show (pie_pr j).val ≤ j.val
      exact Nat.sub_le _ _
    have hl : lam j ≤ lam (pie_pr j) := hlam hprj
    have hg : pie_g lam mu = pie_sw mu j := by
      unfold pie_g
      rw [dif_pos hB, hjdef]
    refine ⟨j, hj.1, by omega, hg, ?_, pie_B_sw hjB hmax (hle _)⟩
    intro k
    by_cases hkj : k = j
    · rw [hkj, pie_sw_self]
      have := hle (pie_pr j)
      omega
    · by_cases hkp : k = pie_pr j
      · rw [hkp, pie_sw_pr mu hj.1]
        omega
      · rw [pie_sw_other mu hkj hkp]
        exact hle k
  refine Finset.sum_involution (fun mu _ => pie_g lam mu) ?_ ?_ ?_ ?_
  · intro mu hmu
    have hmu' := hmu
    rw [Finset.mem_filter, pie_mem_S] at hmu'
    obtain ⟨⟨hle, -⟩, hB⟩ := hmu'
    obtain ⟨j, hj0, hj1, hg, -, -⟩ := key mu hle hB
    show alt n (mu + rhoN n) + alt n (pie_g lam mu + rhoN n) = 0
    rw [hg, pie_sw_rho mu hj0 hj1, pie_alt_swap n _ (pie_pr_ne hj0)]
    first
    | exact add_neg_cancel _
    | exact add_right_neg _
    | simp
  · intro mu hmu hne
    have hmu' := hmu
    rw [Finset.mem_filter, pie_mem_S] at hmu'
    obtain ⟨⟨hle, -⟩, hB⟩ := hmu'
    obtain ⟨j, hj0, hj1, hg, -, -⟩ := key mu hle hB
    show pie_g lam mu ≠ mu
    rw [hg]
    intro heq
    apply hne
    have e := pie_sw_rho mu hj0 hj1
    rw [heq] at e
    have e2 := congrFun e j
    simp only [Function.comp_apply, Equiv.swap_apply_right] at e2
    exact pie_alt_zero n _ (pie_pr_ne hj0) e2.symm
  · intro mu hmu
    have hmu' := hmu
    rw [Finset.mem_filter, pie_mem_S] at hmu'
    obtain ⟨⟨hle, hsum⟩, hB⟩ := hmu'
    obtain ⟨j, hj0, hj1, hg, hle', hne', -⟩ := key mu hle hB
    show pie_g lam mu ∈ (pie_S lam b).filter (fun mu => (pie_B lam mu).Nonempty)
    rw [hg, Finset.mem_filter, pie_mem_S]
    exact ⟨⟨hle', by rw [pie_sw_sum mu hj0 hj1, hsum]⟩, hne'⟩
  · intro mu hmu
    have hmu' := hmu
    rw [Finset.mem_filter, pie_mem_S] at hmu'
    obtain ⟨⟨hle, -⟩, hB⟩ := hmu'
    obtain ⟨j, hj0, hj1, hg, -, hne', hmax'⟩ := key mu hle hB
    show pie_g lam (pie_g lam mu) = mu
    rw [hg]
    unfold pie_g
    rw [dif_pos hne', hmax', pie_sw_sw mu hj0 hj1]
end Formalism.MainNotions.G.GLWeightTheory
