-- Prove2me | solution 1 for GMCPBandit.Regret.lemma_EC_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:40:44.195904+00:00
-- url     : https://prove2.me/submissions/3a42f275-5653-41d8-a960-820cfd05bf3b

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory
open GMCPBandit.Regret

theorem solution {d n : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (A : Finset (Fin n)) (hA : A.Nonempty) (S : Finset (Fin d)) (κ s : ℝ) (u : Fin d → ℝ)
    (hRE : κ / (2 * s) * l1 (restrictTo S u) ^ 2 ≤ (∑ j ∈ A, c j * (x j ⬝ᵥ u) ^ 2) / A.card) :
    (A.card : ℝ) * κ / (2 * n * s) * l1 (restrictTo S u) ^ 2 ≤ (∑ j, c j * (x j ⬝ᵥ u) ^ 2) / n := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hn : (0 : ℝ) < n := by
    have : A.card ≤ n := by simpa using Finset.card_le_univ A
    exact_mod_cast lt_of_lt_of_le hA.card_pos this
  have hsub : ∑ j ∈ A, c j * (x j ⬝ᵥ u) ^ 2 ≤ ∑ j, c j * (x j ⬝ᵥ u) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun j _ _ => mul_nonneg (hc j) (sq_nonneg _))
  have e : (A.card : ℝ) * κ / (2 * n * s) * l1 (restrictTo S u) ^ 2
      = (A.card / n) * (κ / (2 * s) * l1 (restrictTo S u) ^ 2) := by
    rcases eq_or_ne s 0 with hs | hs
    · simp [hs]
    · field_simp
  rw [e]
  calc (A.card / n : ℝ) * (κ / (2 * s) * l1 (restrictTo S u) ^ 2)
      ≤ (A.card / n) * ((∑ j ∈ A, c j * (x j ⬝ᵥ u) ^ 2) / A.card) :=
        mul_le_mul_of_nonneg_left hRE (by positivity)
    _ = (∑ j ∈ A, c j * (x j ⬝ᵥ u) ^ 2) / n := by field_simp
    _ ≤ (∑ j, c j * (x j ⬝ᵥ u) ^ 2) / n := div_le_div_of_nonneg_right hsub hn.le

