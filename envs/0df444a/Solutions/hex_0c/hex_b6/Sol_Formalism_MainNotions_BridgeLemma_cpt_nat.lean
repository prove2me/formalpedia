-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cpt_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:32.604603+00:00
-- url     : https://prove2.me/submissions/30996b09-8d15-41e6-a7d4-e808fc71ed8f

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_4c.hex_9e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellPt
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
open Formalism.MainNotions.S
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {K : Type} [Field K] : ∀ (n : ℕ) (σ : ℕ → ℕ) (τ : ℕ → K),
    (∀ i, i < n → σ i < n) → (∀ i, i < n → ∀ j, j < n → σ i = σ j → i = j) → (∀ v, v < n → ∃ i, i < n ∧ σ i = v) →
    (∀ i, i < n → τ i ≠ 0) →
    (∀ c b, c < b → b < n → σ c = σ b + 1 → b = c + 1 ∧ τ b = τ c) →
    ∃ bs : List (K × ℕ), (∀ x ∈ bs, x.1 ≠ 0 ∧ 1 ≤ x.2) ∧ (bs.map Prod.snd).sum = n ∧
      ∀ a, a < n → ∀ b, b < n → ptEntry bs a b = if a = σ b then τ b else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ τ hmap hinj hsurj hτ hP
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ⟨[], by simp, by simp, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
    · obtain ⟨s, hs⟩ : ∃ s, s = σ 0 + 1 := ⟨_, rfl⟩
      have hsn : s ≤ n := by have := hmap 0 hpos; omega
      have hs1 : 1 ≤ s := by omega

      have c1 : ∀ i, i < s → σ i = s - 1 - i ∧ τ i = τ 0 := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ihi =>
          intro hi
          rcases Nat.eq_zero_or_pos i with hi0 | hipos
          · subst hi0
            exact ⟨by omega, rfl⟩
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            obtain ⟨e1, e2⟩ := ihi i' (by omega) (by omega)
            obtain ⟨b, hbn, hb⟩ := hsurj (s - 1 - (i' + 1)) (by omega)
            have hbi : i' + 1 ≤ b := by
              by_contra hlt
              have := (ihi b (by omega) (by omega)).1
              omega
            obtain ⟨f1, f2⟩ := hP i' b (by omega) hbn (by omega)
            subst f1
            exact ⟨hb, f2.trans e2⟩

      have c2 : ∀ i, s ≤ i → i < n → s ≤ σ i := by
        intro i hi hin
        by_contra hlt
        have hj : s - 1 - σ i < s := by omega
        have e := (c1 (s - 1 - σ i) hj).1
        have := hinj i hin (s - 1 - σ i) (by omega) (by omega)
        omega
      obtain ⟨bs, hb1, hb2, hb3⟩ := ih (n - s) (by omega) (fun i => σ (i + s) - s) (fun i => τ (i + s))
        (fun i hi => by
          have h1 := hmap (i + s) (by omega)
          have h2 := c2 (i + s) (by omega) (by omega)
          show σ (i + s) - s < n - s
          omega)
        (fun i hi j hj hij => by
          have h1 := c2 (i + s) (by omega) (by omega)
          have h2 := c2 (j + s) (by omega) (by omega)
          have h3 : σ (i + s) - s = σ (j + s) - s := hij
          have := hinj (i + s) (by omega) (j + s) (by omega) (by omega)
          omega)
        (fun v hv => by
          obtain ⟨i, hin, hi⟩ := hsurj (v + s) (by omega)
          have his : s ≤ i := by
            by_contra hlt
            have := (c1 i (by omega)).1
            omega
          refine ⟨i - s, by omega, ?_⟩
          show σ (i - s + s) - s = v
          rw [Nat.sub_add_cancel his, hi]
          omega)
        (fun i hi => hτ (i + s) (by omega))
        (fun c b hcb hbn hv => by
          have h1 := c2 (c + s) (by omega) (by omega)
          have h2 := c2 (b + s) (by omega) (by omega)
          have h3 : σ (c + s) - s = σ (b + s) - s + 1 := hv
          obtain ⟨f1, f2⟩ := hP (c + s) (b + s) (by omega) (by omega) (by omega)
          exact ⟨by omega, f2⟩)
      refine ⟨(τ 0, s) :: bs, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hτ 0 hpos, hs1⟩
        · exact hb1 x hx
      · simp only [List.map_cons, List.sum_cons, hb2]
        omega
      · intro a ha b hb
        simp only [ptEntry]
        by_cases h1 : a < s ∧ b < s
        · rw [if_pos h1]
          obtain ⟨e1, e2⟩ := c1 b h1.2
          by_cases h2 : a + b + 1 = s
          · rw [if_pos h2, if_pos (by omega), e2]
          · rw [if_neg h2, if_neg (by omega)]
        · rw [if_neg h1]
          by_cases h2 : s ≤ a ∧ s ≤ b
          · rw [if_pos h2, hb3 (a - s) (by omega) (b - s) (by omega)]
            have e0 : b - s + s = b := Nat.sub_add_cancel h2.2
            have h3 := c2 b h2.2 hb
            simp only [e0]
            by_cases h4 : a = σ b
            · rw [if_pos h4, if_pos (by omega)]
            · rw [if_neg h4, if_neg (by omega)]
          · rw [if_neg h2]
            rcases Nat.lt_or_ge b s with hbs | hbs
            · have := (c1 b hbs).1
              rw [if_neg (by omega)]
            · have := c2 b hbs hb
              rw [if_neg (by omega)]
end Formalism.MainNotions.BridgeLemma
