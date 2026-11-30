-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.stmtNumE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:31:33.083738+00:00
-- url     : https://prove2.me/submissions/46da84cc-457d-48ab-8f4d-ba38b0bc3e5f

import Definitions.hex_d3.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSummableMin
import Definitions.hex_36.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumEOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
open Classical
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (C₀ : ℝ) (h : nc_Need C₀) : Formalism.MainNotions.FormalGroupSystem.NumericalComparisonUniform := by
  have two_le : ∀ (p : ℕ) (x : ℝ), 1 ≤ Real.logb (p : ℝ) x → 2 ≤ p := by
    intro p x hx
    by_contra hc
    have hp2 : p < 2 := by omega
    interval_cases p <;> simp [Real.logb] at hx <;> linarith
  have geom : ∀ p : ℕ, 2 ≤ p →
      HasSum (fun e : ℕ => 1 / (p : ℝ) ^ (2 * e + 1)) (Formalism.MainNotions.FormalGroupSystem.gam p) := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hp0 : (0 : ℝ) < p := by linarith
    have hr0 : 0 ≤ (1 / (p : ℝ)) ^ 2 := by positivity
    have hr1 : (1 / (p : ℝ)) ^ 2 < 1 := by
      rw [div_pow, one_pow, div_lt_one (pow_pos hp0 2)]; nlinarith
    have hh := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 / (p : ℝ))
    have hf : (fun e : ℕ => 1 / (p : ℝ) ^ (2 * e + 1)) =
        fun i : ℕ => 1 / (p : ℝ) * ((1 / (p : ℝ)) ^ 2) ^ i := by
      funext e
      rw [← pow_mul, ← pow_succ', one_div_pow]
    have hv : Formalism.MainNotions.FormalGroupSystem.gam p = 1 / (p : ℝ) * (1 - (1 / (p : ℝ)) ^ 2)⁻¹ := by
      rw [show (1 : ℝ) - (1 / (p : ℝ)) ^ 2 = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 by
        rw [div_pow, one_pow, sub_div, div_self (pow_ne_zero 2 hp0.ne')], inv_div]
      unfold Formalism.MainNotions.FormalGroupSystem.gam
      rw [← mul_div_assoc, pow_two, ← mul_assoc, one_div_mul_cancel hp0.ne', one_mul]
    rw [hf, hv]
    exact hh
  have minsum : ∀ (p : ℕ), 2 ≤ p → ∀ (a b : ℝ) (C Z : ℕ → ℝ), b ≤ a → 0 ≤ a →
      (∀ e, 0 ≤ C e) → (∀ e, C e ≤ Z e) →
      ∑' e : ℕ, min (a / (p : ℝ) ^ (2 * e + 1)) (C e) -
        ∑' e : ℕ, min (b / (p : ℝ) ^ (2 * e + 1)) (Z e) ≤ Formalism.MainNotions.FormalGroupSystem.gam p * (a - b) := by
    intro p hp a b C Z hba ha hC0 hCZ
    have hg := geom p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq : ∀ e : ℕ, (0 : ℝ) < (p : ℝ) ^ (2 * e + 1) := fun e => pow_pos hp0 _
    have hsa : Summable (fun e : ℕ => a / (p : ℝ) ^ (2 * e + 1)) :=
      (hg.summable.mul_left a).congr (fun e => mul_one_div a _)
    have hsb : Summable (fun e : ℕ => b / (p : ℝ) ^ (2 * e + 1)) :=
      (hg.summable.mul_left b).congr (fun e => mul_one_div b _)
    have hf1 : Summable (fun e : ℕ => min (a / (p : ℝ) ^ (2 * e + 1)) (C e)) :=
      Summable.of_nonneg_of_le (fun e => le_min (div_nonneg ha (hq e).le) (hC0 e))
        (fun e => min_le_left _ _) hsa
    have hf2 : Summable (fun e : ℕ => min (b / (p : ℝ) ^ (2 * e + 1)) (Z e)) := by
      rcases le_or_gt 0 b with hb | hb
      · exact Summable.of_nonneg_of_le
          (fun e => le_min (div_nonneg hb (hq e).le) ((hC0 e).trans (hCZ e)))
          (fun e => min_le_left _ _) hsb
      · refine hsb.congr (fun e => ?_)
        have hneg : b / (p : ℝ) ^ (2 * e + 1) < 0 := div_neg_of_neg_of_pos hb (hq e)
        exact (min_eq_left (by linarith [hC0 e, hCZ e])).symm
    have hm := hg.mul_left (a - b)
    rw [mul_comm (Formalism.MainNotions.FormalGroupSystem.gam p)]
    refine hasSum_le (fun e => ?_) (hf1.hasSum.sub hf2.hasSum) hm
    show min (a / (p : ℝ) ^ (2 * e + 1)) (C e) - min (b / (p : ℝ) ^ (2 * e + 1)) (Z e) ≤
      (a - b) * (1 / (p : ℝ) ^ (2 * e + 1))
    have hbq : b / (p : ℝ) ^ (2 * e + 1) ≤ a / (p : ℝ) ^ (2 * e + 1) := by
      gcongr <;> exact hba
    have h1 : min (b / (p : ℝ) ^ (2 * e + 1)) (C e) ≤ min (b / (p : ℝ) ^ (2 * e + 1)) (Z e) :=
      min_le_min_left _ (hCZ e)
    have h2 : min (a / (p : ℝ) ^ (2 * e + 1)) (C e) - min (b / (p : ℝ) ^ (2 * e + 1)) (C e) ≤
        a / (p : ℝ) ^ (2 * e + 1) - b / (p : ℝ) ^ (2 * e + 1) := by
      rcases le_total (b / (p : ℝ) ^ (2 * e + 1)) (C e) with hh | hh
      · rw [min_eq_left hh]; linarith [min_le_left (a / (p : ℝ) ^ (2 * e + 1)) (C e)]
      · rw [min_eq_right hh, min_eq_right (hh.trans hbq)]; linarith
    have h3 : a / (p : ℝ) ^ (2 * e + 1) - b / (p : ℝ) ^ (2 * e + 1) =
        (a - b) * (1 / (p : ℝ) ^ (2 * e + 1)) := by ring
    linarith
  have gBcmp : ∀ {n : ℕ} (p : ℕ), 2 ≤ p → ∀ (TT S1 S2 : Finset (Fin n)), S1 ⊆ TT → S2 = S1 →
      ∀ (A B : Fin n → ℝ) (C Z : Fin n → ℕ → ℝ) (dl de : ℝ),
      (∀ s ∈ TT, B s ≤ A s) → (∀ s, 0 ≤ A s) → (∀ s e, 0 ≤ C s e) → (∀ s e, C s e ≤ Z s e) →
      de ≤ dl →
      Formalism.MainNotions.FormalGroupSystem.gam p * ∑ s ∈ TT, B s -
                ∑ s ∈ S1, ∑' e : ℕ, min (B s / (p : ℝ) ^ (2 * e + 1)) (Z s e) - dl ≤
        Formalism.MainNotions.FormalGroupSystem.gam p * ∑ s ∈ TT, A s -
          ∑ s ∈ S2, ∑' e : ℕ, min (A s / (p : ℝ) ^ (2 * e + 1)) (C s e) - de := by
    intro n p hp TT S1 S2 hS hS21 A B C Z dl de hBA hA0 hC0 hCZ hde
    rw [hS21]
    have hg0 : 0 ≤ Formalism.MainNotions.FormalGroupSystem.gam p :=
      hasSum_le (fun e => div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
        hasSum_zero (geom p hp)
    have key : ∑ s ∈ S1, (∑' e : ℕ, min (A s / (p : ℝ) ^ (2 * e + 1)) (C s e) -
        ∑' e : ℕ, min (B s / (p : ℝ) ^ (2 * e + 1)) (Z s e)) ≤
        ∑ s ∈ TT, Formalism.MainNotions.FormalGroupSystem.gam p * (A s - B s) :=
      (Finset.sum_le_sum (fun s hs => minsum p hp (A s) (B s) (C s) (Z s) (hBA s (hS hs))
        (hA0 s) (hC0 s) (hCZ s))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hS
          (fun s hs _ => mul_nonneg hg0 (sub_nonneg.2 (hBA s hs))))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub] at key
    linarith
  have gAcmp : ∀ {n : ℕ} (p : ℕ), 2 ≤ p → ∀ (TT : Finset (Fin n)) (A B : Fin n → ℝ)
      (C Z : Fin n → ℕ → ℝ) (E F : Fin n → ℕ → Prop) (iE : ∀ s e, Decidable (E s e))
      (iF : ∀ s e, Decidable (F s e)) (dl de : ℝ),
      (∀ s ∈ TT, B s ≤ A s) → (∀ s, 0 ≤ A s) → (∀ s e, 0 ≤ C s e) → (∀ s e, C s e ≤ Z s e) →
      (∀ s ∈ TT, ∀ e, F s e → E s e) → de ≤ dl →
      ∑ s ∈ TT, ∑' e : ℕ, @ite ℝ (E s e) (iE s e) 0 (max 0 (B s / (p : ℝ) ^ (2 * e + 1) - Z s e)) -
          dl ≤
        ∑ s ∈ TT, ∑' e : ℕ, @ite ℝ (F s e) (iF s e) 0 (max (A s / (p : ℝ) ^ (2 * e + 1) - C s e) 0) -
          de := by
    intro n p hp TT A B C Z E F iE iF dl de hBA hA0 hC0 hCZ hFE hde
    have hg := geom p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq : ∀ e : ℕ, (0 : ℝ) < (p : ℝ) ^ (2 * e + 1) := fun e => pow_pos hp0 _
    have hsum : ∑ s ∈ TT, ∑' e : ℕ,
          @ite ℝ (E s e) (iE s e) 0 (max 0 (B s / (p : ℝ) ^ (2 * e + 1) - Z s e)) ≤
        ∑ s ∈ TT, ∑' e : ℕ,
          @ite ℝ (F s e) (iF s e) 0 (max (A s / (p : ℝ) ^ (2 * e + 1) - C s e) 0) := by
      refine Finset.sum_le_sum (fun s hs => ?_)
      have hle : ∀ e : ℕ,
          @ite ℝ (E s e) (iE s e) 0 (max 0 (B s / (p : ℝ) ^ (2 * e + 1) - Z s e)) ≤
            @ite ℝ (F s e) (iF s e) 0 (max (A s / (p : ℝ) ^ (2 * e + 1) - C s e) 0) := by
        intro e
        have hbq : B s / (p : ℝ) ^ (2 * e + 1) ≤ A s / (p : ℝ) ^ (2 * e + 1) := by
          gcongr <;> exact hBA s hs
        by_cases hF : F s e
        · simp only [if_pos (hFE s hs e hF), if_pos hF, le_refl]
        · rw [if_neg hF]
          split_ifs
          · exact le_max_right _ _
          · exact max_le (le_max_right _ _) (le_trans (by linarith [hCZ s e]) (le_max_left _ _))
      have h0 : ∀ e : ℕ,
          0 ≤ @ite ℝ (E s e) (iE s e) 0 (max 0 (B s / (p : ℝ) ^ (2 * e + 1) - Z s e)) := by
        intro e
        split_ifs
        · exact le_refl 0
        · exact le_max_left _ _
      have hR : Summable (fun e : ℕ =>
          @ite ℝ (F s e) (iF s e) 0 (max (A s / (p : ℝ) ^ (2 * e + 1) - C s e) 0)) := by
        refine Summable.of_nonneg_of_le (fun e => ?_) (fun e => ?_)
          ((hg.summable.mul_left (A s)).congr (fun e => mul_one_div (A s) _))
        · split_ifs
          · exact le_refl 0
          · exact le_max_right _ _
        · split_ifs
          · exact div_nonneg (hA0 s) (hq e).le
          · exact max_le (by linarith [hC0 s e]) (div_nonneg (hA0 s) (hq e).le)
      exact hasSum_le hle (Summable.of_nonneg_of_le h0 hle hR).hasSum hR.hasSum
    linarith
  refine ⟨C₀, ?_⟩
  intro D L X Y K h1 h2 h3 hr hx hS hT hTied u w hg hlog t0 ht0 j hj
  obtain ⟨hLoc, hDe, hPr⟩ := h D L X Y K h1 h2 h3 ⟨hr, hx⟩ hS hT hTied u w hg hlog t0 ht0 j hj
  have hp := two_le _ _ hlog
  dsimp only [nc_Loc] at hLoc
  obtain ⟨hgU, hg0, hya, hal0, hcap, hcap0, hEx⟩ := hLoc
  refine ⟨?_, ?_, hPr⟩
  · rw [hgU]
    unfold Formalism.MainNotions.FormalGroupSystem.gB
    refine gBcmp _ hp _ _ _ ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx
      exact hx.1
    · ext x
      simp only [Finset.mem_filter]
    · intro s hs
      exact hya s hs
    · intro s
      exact_mod_cast hal0 s
    · intro s e
      exact_mod_cast hcap0 _
    · intro s e
      exact hcap _
    · exact hDe
  · rw [hg0]
    unfold Formalism.MainNotions.FormalGroupSystem.gA
    refine gAcmp _ hp _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s hs
      exact hya s hs
    · intro s
      exact_mod_cast hal0 s
    · intro s e
      exact_mod_cast hcap0 _
    · intro s e
      exact hcap _
    · intro s hs e he
      exact hEx s hs e he
    · exact hDe
end Formalism.MainNotions.FormalGroupSystem.Pf
