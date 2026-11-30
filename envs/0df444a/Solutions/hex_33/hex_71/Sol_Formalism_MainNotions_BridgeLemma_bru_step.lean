-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.bru_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:49.71826+00:00
-- url     : https://prove2.me/submissions/91df5ea8-f5fd-4670-ad1d-bb71901e216a

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMul
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Theorems.hex_47.hex_1d.Thm_Formalism_MainNotions_BridgeLemma_bruL_apply
import Theorems.hex_f0.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_bruU_apply
import Theorems.hex_5a.hex_70.Thm_Formalism_MainNotions_BridgeLemma_bru_left
import Theorems.hex_83.hex_72.Thm_Formalism_MainNotions_BridgeLemma_bru_right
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {m : ℕ} (hm : m < n) (M : Matrix (Fin n) (Fin n) K) (hdet : M.det ≠ 0) (σ : Fin n → Fin n)
    (h : bruRed m M σ) :
    ∃ (L U M' : Matrix (Fin n) (Fin n) K) (σ' : Fin n → Fin n), IsLoUni L ∧ IsUpUni U ∧ M = L * M' * U ∧
      bruRed (m + 1) M' σ' := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨q, hq⟩ : ∃ q : Fin n, q.val = m := ⟨⟨m, hm⟩, rfl⟩
  have hne : ∃ a, M a q ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero q hc)
  obtain ⟨p, hp, hmin⟩ : ∃ p, M p q ≠ 0 ∧ ∀ a, a < p → M a q = 0 := by
    have hs : (Finset.univ.filter (fun a => M a q ≠ 0)).Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, by simp [ha]⟩
    refine ⟨(Finset.univ.filter (fun a => M a q ≠ 0)).min' hs, ?_, ?_⟩
    · have := Finset.min'_mem _ hs
      simpa using this
    · intro a ha
      by_contra hc
      have hmem : a ∈ Finset.univ.filter (fun a => M a q ≠ 0) := by simp [hc]
      exact absurd (Finset.min'_le _ a hmem) (not_le.2 ha)
  have hqb : ∀ b : Fin n, b.val < m → q ≠ b := by
    intro b hb e
    rw [← e, hq] at hb
    exact lt_irrefl _ hb
  have hpσ : ∀ b : Fin n, b.val < m → p ≠ σ b := by
    intro b hb e
    exact hp (e ▸ h4 b hb q (hqb b hb))
  have hrow : ∀ c : Fin n, c.val < m → M p c = 0 := fun c hc => h3 c hc p (hpσ c hc)
  have hcase : ∀ b : Fin n, b.val < m + 1 → b = q ∨ b.val < m := by
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext (h.trans hq.symm))
  obtain ⟨u, hu⟩ : ∃ u : Fin n → K, ∀ a, u a = if a = p then 0 else M a q / M p q := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin n → K, ∀ c, w c = if c = q then 0 else M p c / M p q := ⟨_, fun _ => rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Fin n) (Fin n) K, ∀ a c, M' a c =
      if a = p then (if c = q then M p q else 0) else M a c - M a q / M p q * M p c :=
    ⟨Matrix.of fun a c => if a = p then (if c = q then M p q else 0) else M a c - M a q / M p q * M p c,
      fun _ _ => rfl⟩
  refine ⟨bruL u p, bruU w q, M', Function.update σ q p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · rw [bruL_apply, if_neg (ne_of_lt hij), zero_add]
      by_cases hj : j = p
      · subst hj
        rw [hu, if_neg (ne_of_lt hij), hmin i hij, zero_div, zero_mul]
      · rw [if_neg hj, mul_zero]
    · subst hij
      rw [bruL_apply, if_pos rfl, hu]
      by_cases hi : i = p
      · rw [if_pos hi, zero_mul, add_zero]
      · rw [if_neg hi, if_neg hi, mul_zero, add_zero]
  · intro i j
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · rw [bruU_apply, if_neg (ne_of_gt hij), zero_add]
      by_cases hi : i = q
      · subst hi
        rw [hw, if_neg (ne_of_lt hij), hrow j (by rw [← hq]; exact hij), zero_div, mul_zero]
      · rw [if_neg hi, zero_mul]
    · subst hij
      rw [bruU_apply, if_pos rfl, hw]
      by_cases hi : i = q
      · rw [if_pos hi, if_pos hi, mul_zero, add_zero]
      · rw [if_neg hi, zero_mul, add_zero]
  · ext a c
    rw [bru_right, bru_left, bru_left, hu, hw, hM', hM', hM', hM']
    by_cases ha : a = p
    · subst ha
      by_cases hc : c = q
      · subst hc
        simp
      · simp only [if_true, if_neg hc]
        field_simp
        ring
    · by_cases hc : c = q
      · subst hc
        simp only [if_true, if_neg ha]
        field_simp
        ring
      · simp only [if_true, if_neg ha, if_neg hc]
        field_simp
        ring
  · intro b b' hb hb' e
    rcases hcase b hb with rfl | hb1
    · rcases hcase b' hb' with rfl | hb1'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (hqb b' hb1').symm] at e
        exact absurd e (hpσ b' hb1')
    · rcases hcase b' hb' with rfl | hb1'
      · rw [Function.update_self, Function.update_of_ne (hqb b hb1).symm] at e
        exact absurd e.symm (hpσ b hb1)
      · rw [Function.update_of_ne (hqb b hb1).symm, Function.update_of_ne (hqb b' hb1').symm] at e
        exact h1 b b' hb1 hb1' e
  · intro b hb
    rcases hcase b hb with rfl | hb1
    · rw [Function.update_self, hM', if_pos rfl, if_pos rfl]
      exact hp
    · rw [Function.update_of_ne (hqb b hb1).symm, hM', if_neg (hpσ b hb1).symm,
        h4 b hb1 q (hqb b hb1), zero_div, zero_mul, sub_zero]
      exact h2 b hb1
  · intro b hb a ha
    rcases hcase b hb with rfl | hb1
    · rw [Function.update_self] at ha
      rw [hM', if_neg ha, div_mul_cancel₀ _ hp, sub_self]
    · rw [Function.update_of_ne (hqb b hb1).symm] at ha
      rw [hM']
      by_cases hap : a = p
      · rw [if_pos hap, if_neg (hqb b hb1).symm]
      · rw [if_neg hap, h3 b hb1 a ha, hrow b hb1, mul_zero, sub_zero]
  · intro b hb c hc
    rcases hcase b hb with rfl | hb1
    · rw [Function.update_self, hM', if_pos rfl, if_neg hc]
    · rw [Function.update_of_ne (hqb b hb1).symm, hM', if_neg (hpσ b hb1).symm,
        h4 b hb1 c hc, h4 b hb1 q (hqb b hb1), zero_div, zero_mul, sub_zero]
end Formalism.MainNotions.BridgeLemma
