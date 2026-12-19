-- Prove2me | solution 1 for ChoresWMMS.property_2_cost_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:40:44.489861+00:00
-- url     : https://prove2.me/submissions/d9209db4-1ff7-4613-8f14-eeb662e73ac7

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

open ChoresWMMS Finset

theorem solution (k i : ℕ) :
    (∀ e : T4Item k, i + 1 < T4.itemGroup e →
      T4.cost k i e = T4.cost k (i + 1) e) ∧
    (∀ e' : T4Item k, T4.isM2 (i + 1) e' = true →
      T4.cost k (i + 1) e' = T4.weight k (i + 1) ∧
      T4.cost k i e' = T4.weight k (i + 1) / 2 ∧
      T4.cost k i e' < T4.cost k (i + 1) e') := by
  have hwpos : ∀ j, 0 < T4.weight k j := by
    intro j; unfold T4.weight; split_ifs <;> positivity
  refine ⟨?_, ?_⟩
  · intro e he
    rcases e with u | ⟨g, p | p⟩
    · simp [T4.itemGroup] at he
    · simp only [T4.itemGroup] at he
      simp only [T4.cost]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp only [T4.itemGroup] at he
      simp only [T4.cost]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro e' he'
    rcases e' with u | ⟨g, p | p⟩
    · simp [T4.isM2] at he'
    · simp [T4.isM2] at he'
    · simp only [T4.isM2, decide_eq_true_eq] at he'
      have h1 : T4.cost k (i + 1) (Sum.inr ⟨g, Sum.inr p⟩) = T4.weight k (i + 1) := by
        simp only [T4.cost]; rw [if_neg (by omega), if_pos he']
      have h2 : T4.cost k i (Sum.inr ⟨g, Sum.inr p⟩) = T4.weight k (i + 1) / 2 := by
        simp only [T4.cost]; rw [if_neg (by omega), if_neg (by omega), he']
      refine ⟨h1, h2, ?_⟩
      rw [h1, h2]; linarith [hwpos (i + 1)]
