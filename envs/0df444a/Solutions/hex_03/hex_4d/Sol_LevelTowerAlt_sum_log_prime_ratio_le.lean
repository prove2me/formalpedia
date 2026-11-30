-- Prove2me | solution 1 for LevelTowerAlt.sum_log_prime_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:39.064868+00:00
-- url     : https://prove2.me/submissions/fa98fe77-bf78-410c-b7d3-5302572215ce

import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_de.hex_f9.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SumLogPrimeRatioLe
import Theorems.hex_e8.hex_27.Thm_LevelTowerAlt_log_div_pred_le
import Theorems.hex_48.hex_17.Thm_GlobalTheory_PrimeLogSum_sum_log_div_pred_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S S₀ : Finset ℕ) (B : ℕ), 2 ≤ B → (∀ p ∈ S, p.Prime ∧ (p ≤ B ∨ p ∈ S₀)) → S₀.card ≤ B → ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ C * Real.log B := by
  refine ⟨8, by norm_num, fun S S₀ B hB hS hcard => ?_⟩
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hBne : (B : ℝ) ≠ 0 := hB0.ne'
  have hlogB : 0.6931471803 < Real.log B :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hB2)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ B)]
  have hsmall : ∑ p ∈ S with p ≤ B, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log B + 2.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (GlobalTheory.PrimeLogSum.sum_log_div_pred_le B)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hp.2), (hS p hp.1).1⟩
    · intro p hp _
      have hpr := (Finset.mem_filter.1 hp).2
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hlarge : ∑ p ∈ S with ¬ p ≤ B, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 3 * Real.log B := by
    have hsub : S.filter (fun p => ¬ p ≤ B) ⊆ S₀ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact (hS p hp.1).2.resolve_left hp.2
    have hc : ((S.filter (fun p => ¬ p ≤ B)).card : ℝ) ≤ B := by
      exact_mod_cast (Finset.card_le_card hsub).trans hcard
    refine (Finset.sum_le_card_nsmul _ _ (3 * Real.log B / B) ?_).trans ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact LevelTowerAlt.log_div_pred_le p B hB (not_le.1 hp.2)
    · rw [nsmul_eq_mul]
      calc _ ≤ (B : ℝ) * (3 * Real.log B / B) :=
            mul_le_mul_of_nonneg_right hc (div_nonneg (by linarith) hB0.le)
        _ = 3 * Real.log B := by field_simp
  linarith
end LevelTowerAlt
