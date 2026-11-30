-- Prove2me | solution 1 for TriFreeEst247.Aux.exists_far_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:17:49.211371+00:00
-- url     : https://prove2.me/submissions/ef69093b-2e34-47a8-aeeb-8f5582f3a238

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal symmDiff

namespace TriFreeEst247.FHEF
open TriFreeEst247.Main

lemma mantel {n : ℕ} (H : Graph n) (hH : triangleFree H) :
    4 * (edges H).card ≤ n ^ 2 := by
  classical
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) (G := H) hH
  simp only [Fintype.card_fin] at h
  have hc : (n % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by norm_num))
  rw [hc, add_zero] at h
  have h2 : (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) * 4 ≤ n ^ 2 := by
    have := Nat.div_mul_le_self ((n ^ 2 - (n % 2) ^ 2) * (2 - 1)) (2 * 2)
    have h3 : (n ^ 2 - (n % 2) ^ 2) * (2 - 1) ≤ n ^ 2 := by
      simp only [Nat.add_one_sub_one, mul_one]; exact Nat.sub_le _ _
    simp only [show 2 * 2 = 4 by norm_num] at this ⊢
    omega
  have : (edges H).card = H.edgeFinset.card := by unfold edges; congr
  rw [this]
  calc 4 * H.edgeFinset.card ≤ 4 * ((n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2)) := by
        apply Nat.mul_le_mul_left; convert h
    _ ≤ n ^ 2 := by rw [mul_comm]; exact h2

lemma top_dist (n : ℕ) (hn : 1 ≤ n) : 1 / 4 - 1 / (2 * (n : ℝ)) ≤ distance (⊤ : Graph n) := by
  classical
  unfold distance
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply le_csInf
  · exact ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩
  · rintro r ⟨H, hH, rfl⟩
    have hm := mantel H hH
    have htop : (edges (⊤ : Graph n)).card = n.choose 2 := by
      unfold edges
      have := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
      rw [Fintype.card_fin] at this
      rw [← this]; congr 1; ext e; simp
    have hsub : (edges (⊤ : Graph n)).card ≤ (edges (⊤ : Graph n) ∆ edges H).card + (edges H).card := by
      calc (edges (⊤ : Graph n)).card ≤ (edges (⊤ : Graph n) \ edges H).card + (edges H).card :=
            Finset.card_le_card_sdiff_add_card
        _ ≤ _ := by
          gcongr
          rw [symmDiff_def]; exact le_sup_left
    rw [htop] at hsub
    have hr1 : ((n.choose 2 : ℕ) : ℝ) ≤ ((edges (⊤ : Graph n) ∆ edges H).card : ℝ) + (edges H).card := by
      exact_mod_cast hsub
    have hr2 : (4 : ℝ) * (edges H).card ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
    rw [Nat.cast_choose_two] at hr1
    rw [le_div_iff₀ (by positivity)]
    have : (1 / 4 - 1 / (2 * (n : ℝ))) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 4 - (n : ℝ) / 2 := by
      field_simp
    rw [this]
    nlinarith

end TriFreeEst247.FHEF

open TriFreeEst247.Main in
theorem solution (ε : ℝ) (hε : ε < 1 / 4) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ G : Graph n, ε ≤ distance G := by
  set n := ⌈1 / (2 * (1 / 4 - ε))⌉₊ + 1 with hn
  have hpos : 0 < 1 / 4 - ε := by linarith
  refine ⟨n, by omega, ⊤, le_trans ?_ (TriFreeEst247.FHEF.top_dist n (by omega))⟩
  have h1 : 1 / (2 * (1 / 4 - ε)) ≤ (n : ℝ) := by
    rw [hn]; push_cast
    linarith [Nat.le_ceil (1 / (2 * (1 / 4 - ε)))]
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) h1
  have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 - ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  linarith
