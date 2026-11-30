-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.tape_independent_attempts_failure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:59.015541+00:00
-- url     : https://prove2.me/submissions/ef1e91e8-8e50-465a-a3c7-7cb6f733b478

import Theorems.hex_f7.hex_67.Thm_SubsetSumPartialMatch_SubsetSum_tape_block_product
import Theorems.hex_e5.hex_ac.Thm_SubsetSumPartialMatch_SubsetSum_tape_bits_uniform_pair

open scoped ENNReal
open SubsetSumPartialMatch.SubsetSum

theorem solution (u m off : ℕ) (F : Fin m → ℕ → ℕ → Prop) (δ : ℝ)
    (hF : ∀ j, hashProb (2 ^ u) (F j) ≤ 1 - δ) :
    tapeMeasure {ω | ∀ j : Fin m, F j (decodeAlpha (tapeBlock ω off (2 * u) j))
        (decodeBeta (tapeBlock ω off (2 * u) j))} ≤ ENNReal.ofReal ((1 - δ) ^ m) := by
  classical
  let S : Fin m → Finset (Fin (2 * u) → Bool) := fun j =>
    Finset.univ.filter fun b => F j (decodeAlpha b) (decodeBeta b)
  have hset : {ω : ℕ → Bool | ∀ j : Fin m, F j (decodeAlpha (tapeBlock ω off (2 * u) j))
      (decodeBeta (tapeBlock ω off (2 * u) j))} =
      {ω | ∀ j : Fin m, tapeBlock ω off (2 * u) j ∈ S j} := by
    ext ω; simp [S]
  rw [hset, tape_block_product]
  have hnn : ∀ j, 0 ≤ hashProb (2 ^ u) (F j) := fun j => by unfold hashProb; positivity
  have hj : ∀ j, ((S j).card : ℝ≥0∞) / 2 ^ (2 * u) = ENNReal.ofReal (hashProb (2 ^ u) (F j)) := by
    intro j
    rw [← tape_bits_uniform_pair u (F j), ENNReal.ofReal_div_of_pos (by positivity)]
    simp [S]
  simp_rw [hj]
  by_cases hδ : 0 ≤ 1 - δ
  · rw [ENNReal.ofReal_pow hδ]
    calc ∏ j, ENNReal.ofReal (hashProb (2 ^ u) (F j)) ≤ ∏ _j : Fin m, ENNReal.ofReal (1 - δ) :=
          Finset.prod_le_prod' fun j _ => ENNReal.ofReal_le_ofReal (hF j)
      _ = ENNReal.ofReal (1 - δ) ^ m := by simp
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · exact absurd ((hnn ⟨0, hm⟩).trans (hF _)) hδ
