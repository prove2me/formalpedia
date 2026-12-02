-- Prove2me | solution 1 for ARGFContract.Hardness.independent_gain_properties
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:30:40.112488+00:00
-- url     : https://prove2.me/submissions/0e75e6e4-6a9d-44ea-a3ef-eb664d1bbe44

import Definitions.hex_90.hex_9c.Def_ARGFContract_Hardness_RankConstruction

section
namespace ARGFContract.Dev.P1
open ARGFContract.Hardness Finset

theorem indep_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : G.IsIndepSet (S : Set (Fin n))) :
    S.card ≤ G.indepNum := h.card_le_indepNum

theorem h_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : 0 ≤ independentGain G S := by
  unfold independentGain; split_ifs <;> positivity

theorem h_le_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : independentGain G S ≤ 1 := by
  unfold independentGain; split_ifs
  · have : (S.card : ℚ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ S)
    rw [div_le_one (by exact_mod_cast hn)]; exact this
  · exact zero_le_one

theorem h_le_indep {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    independentGain G S ≤ (G.indepNum : ℚ) / n := by
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  unfold independentGain; split_ifs with h
  · exact div_le_div_of_nonneg_right (by exact_mod_cast indep_card_le G S h) hn'.le
  · positivity

theorem exists_max {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧ S.card = G.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨s, hs.isIndepSet, hs.card_eq⟩

theorem h_eq_of_max {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h : G.IsIndepSet (S : Set (Fin n))) :
    independentGain G S = (S.card : ℚ) / n := by
  unfold independentGain; rw [if_pos h]

theorem maxSubset_eq {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    maxSubset (independentGain G) = (G.indepNum : ℚ) / n := by
  apply le_antisymm
  · unfold maxSubset; exact Finset.sup'_le _ _ (fun S _ => h_le_indep hn G S)
  · obtain ⟨S, hS, hc⟩ := exists_max G
    have : independentGain G S = (G.indepNum : ℚ) / n := by rw [h_eq_of_max G S hS, hc]
    rw [← this]; unfold maxSubset; exact Finset.le_sup' _ (Finset.mem_univ S)

theorem h_subadd {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    independentGain G (A ∪ B) ≤ independentGain G A + independentGain G B := by
  by_cases hU : G.IsIndepSet ((A ∪ B : Finset (Fin n)) : Set (Fin n))
  · have hA : G.IsIndepSet (A : Set (Fin n)) := Set.Pairwise.mono (show ((A : Finset (Fin n)) : Set (Fin n)) ⊆ ((A ∪ B : Finset (Fin n)) : Set (Fin n)) by simp) hU
    have hB : G.IsIndepSet (B : Set (Fin n)) := Set.Pairwise.mono (show ((B : Finset (Fin n)) : Set (Fin n)) ⊆ ((A ∪ B : Finset (Fin n)) : Set (Fin n)) by simp) hU
    rw [h_eq_of_max G _ hU, h_eq_of_max G _ hA, h_eq_of_max G _ hB, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_union_le A B
  · have : independentGain G (A ∪ B) = 0 := by unfold independentGain; rw [if_neg hU]
    rw [this]; exact add_nonneg (h_nonneg G A) (h_nonneg G B)


theorem chk_independent_gain_properties {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (∀ S, 0 ≤ independentGain G S ∧ independentGain G S ≤ 1) ∧
    maxSubset (independentGain G) = (G.indepNum : ℚ) / n ∧
    (∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧ S.card = G.indepNum ∧
      independentGain G S = maxSubset (independentGain G)) ∧
    (∀ A B, independentGain G (A ∪ B) ≤ independentGain G A + independentGain G B) := by
  refine ⟨fun S => ⟨h_nonneg G S, h_le_one hn G S⟩, maxSubset_eq hn G, ?_, h_subadd G⟩
  obtain ⟨S, hS, hc⟩ := exists_max G
  exact ⟨S, hS, hc, by rw [maxSubset_eq hn G, h_eq_of_max G S hS, hc]⟩

end ARGFContract.Dev.P1
end

theorem solution : type_of% @ARGFContract.Dev.P1.chk_independent_gain_properties := @ARGFContract.Dev.P1.chk_independent_gain_properties
