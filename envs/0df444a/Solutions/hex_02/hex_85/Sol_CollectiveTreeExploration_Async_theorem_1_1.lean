-- Prove2me | solution 1 for CollectiveTreeExploration.Async.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:51.565175+00:00
-- url     : https://prove2.me/submissions/67bd8ca5-ebba-4df8-825b-5ac59c768501
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration
import Theorems.hex_9b.hex_42.Thm_CollectiveTreeExploration_Async_theorem_2_1
import Theorems.hex_38.hex_af.Thm_CollectiveTreeExploration_Async_theorem_2_2
import Theorems.hex_62.hex_87.Thm_CollectiveTreeExploration_Async_Optimality_lower_bound

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

theorem solution :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∃ A : ExplorationAlgorithm k, LegalExploration A ∧
      ∀ (T : ExpTree) (σ : ℕ → Fin k), ∃ N : ℕ, ExploredBy A T σ N ∧
        (N : ℝ) ≤ 2 * (T.size : ℝ) + C * ((k : ℝ) * Real.log k ^ 2 * (T.depth : ℝ))) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ A : ExplorationAlgorithm k, LegalExploration A →
      ENNReal.ofReal (c * Real.log k ^ 2) ≤ normalizedRegret A) := by
  refine ⟨?_, CollectiveTreeExploration.Async.Optimality.lower_bound⟩
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨4 * (8192 / Real.log (4 / 3)), by positivity, fun k hk => ?_⟩
  obtain ⟨S, hS⟩ := theorem_2_2 k hk
  obtain ⟨A, hA, hb⟩ := theorem_2_1 k (by omega)
    (fun k' D => 8192 / Real.log (4 / 3) * (k' : ℝ) * Real.log (2 * (k' : ℝ)) ^ 2 * D) S hS
  refine ⟨A, hA, fun T σ => ?_⟩
  obtain ⟨N, hN, hNb⟩ := hb T σ
  refine ⟨N, hN, hNb.trans ?_⟩
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hl2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk1
  have h2k : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h2k0 : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : Real.log (2 * (k : ℝ)) ^ 2 ≤ 4 * Real.log k ^ 2 := by nlinarith
  have hD : (0 : ℝ) ≤ T.depth := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ 8192 / Real.log (4 / 3) * (k : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hsq hc
  have := mul_le_mul_of_nonneg_right this hD
  nlinarith
