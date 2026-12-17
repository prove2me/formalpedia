-- Prove2me | solution 1 for MmsApsXos.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:21:01.088498+00:00
-- url     : https://prove2.me/submissions/e12b35ad-459c-4c4c-87bb-688262b6f8aa

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
open Finset MmsApsXos
theorem solution {m : ℕ} (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (hv : IsValuation v)
    (n : ℕ) (hn : 2 ≤ n) (e : Fin m) (he : e ∈ M) :
    AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) v M ≤
      AnyPriceShare.Bidding.anyPriceDual (1 / ((n : ℝ) - 1)) v (M.erase e) := by
  classical
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  unfold AnyPriceShare.Bidding.anyPriceDual
  apply csSup_le_csSup
  · refine ⟨v M, ?_⟩
    rintro z ⟨w, hw, _, hz, _⟩
    by_contra! h
    have : ∑ T ∈ (M.erase e).powerset, w T = 0 := sum_eq_zero fun T hT =>
      hz T hT ((hv.2 T M ((mem_powerset.mp hT).trans (erase_subset _ _))).trans_lt h)
    linarith
  · refine ⟨v ∅, fun T => if T = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · simp
    · intro T hT
      by_cases h : T = ∅ <;> simp [h]
    · intro T hT h
      by_cases heq : T = ∅ <;> simp_all
    · intro j hj
      simp [le_of_lt hn0]
  · rintro z ⟨w, hw, hpos, hz, hload⟩
    let Q := (M.erase e).powerset
    let a := ∑ T ∈ Q, w T
    have hQ : Q = M.powerset.filter (fun T => e ∉ T) := by
      ext T
      simp [Q, subset_erase]
    have hmass : (∑ T ∈ M.powerset with e ∈ T, w T) + a = 1 := by
      dsimp [a]
      rw [hQ, sum_filter_add_sum_filter_not, hw]
    have hlow : 1 - 1 / (n : ℝ) ≤ a := by linarith [hload e he]
    have ha : 0 < a := by
      have : 1 / (n : ℝ) < 1 := (div_lt_one hn0).2 (by linarith)
      linarith
    have hsub : Q ⊆ M.powerset := fun T hT =>
      mem_powerset.mpr ((mem_powerset.mp hT).trans (erase_subset _ _))
    refine ⟨fun T => w T / a, ?_, ?_, ?_, ?_⟩
    · change (∑ T ∈ Q, w T / a) = 1
      rw [← sum_div, div_self ha.ne']
    · exact fun T hT => div_nonneg (hpos _ (hsub hT)) ha.le
    · intro T hT h
      simp [hz _ (hsub hT) h]
    · intro j hj
      change (∑ T ∈ Q with j ∈ T, w T / a) ≤ _
      rw [← sum_div, div_le_iff₀ ha]
      calc
        _ ≤ ∑ T ∈ M.powerset with j ∈ T, w T := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
          exact fun T hT _ => hpos _ (mem_filter.mp hT).1
        _ ≤ 1 / (n : ℝ) := hload _ (mem_of_mem_erase hj)
        _ ≤ 1 / ((n : ℝ) - 1) * a := by
          rw [one_div_mul_eq_div, le_div_iff₀ hn1]
          calc
            _ = 1 - 1 / (n : ℝ) := by field_simp
            _ ≤ a := hlow
