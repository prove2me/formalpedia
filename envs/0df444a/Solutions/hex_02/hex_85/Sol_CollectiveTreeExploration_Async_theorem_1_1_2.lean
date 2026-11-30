-- Prove2me | solution 2 for CollectiveTreeExploration.Async.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:37:51.434135+00:00
-- url     : https://prove2.me/submissions/9cbec7dc-a118-46ea-8a3a-5c2895f85cb3

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration
import Theorems.hex_a2.hex_ac.Thm_CollectiveTreeExploration_Async_Upper_reduction
import Theorems.hex_ae.hex_60.Thm_CollectiveTreeExploration_Async_Upper_power_regular
import Theorems.hex_7e.hex_a2.Thm_CollectiveTreeExploration_Async_Upper_power_maintains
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
  set K : ℝ := 8192 / Real.log (4 / 3) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨16 * K + 80, by positivity, fun k hk => ?_⟩
  have hS := CollectiveTreeExploration.Async.Upper.power_maintains k hk
  obtain ⟨A, hA, hb⟩ := CollectiveTreeExploration.Async.Upper.reduction k (by omega)
    (fun D => 8192 / Real.log (4 / 3) * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * D) (powerStrategy k) hS
    (CollectiveTreeExploration.Async.Upper.power_regular k)
  refine ⟨A, hA, fun T σ => ?_⟩
  obtain ⟨N, hN, hNb⟩ := hb T σ
  refine ⟨N, hN, hNb.trans ?_⟩
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hl2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlk2 : (1 / 4 : ℝ) ≤ Real.log k ^ 2 := by nlinarith
  have h2k : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h2k0 : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : Real.log (2 * (k : ℝ)) ^ 2 ≤ 4 * Real.log k ^ 2 := by nlinarith
  have hD : (0 : ℝ) ≤ T.depth := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hkD : (0 : ℝ) ≤ k * T.depth := mul_nonneg hk0 hD
  have e1 : 20 * (k : ℝ) * T.depth ≤ 80 * ((k : ℝ) * Real.log k ^ 2 * T.depth) := by
    have := mul_le_mul_of_nonneg_left hlk2 hkD
    nlinarith
  have e2 : 4 * (K * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * T.depth) ≤
      16 * K * ((k : ℝ) * Real.log k ^ 2 * T.depth) := by
    have hc : (0 : ℝ) ≤ K * ((k : ℝ) * T.depth) := by positivity
    have := mul_le_mul_of_nonneg_left hsq hc
    nlinarith
  show 2 * (T.size : ℝ) + 4 * (K * (k : ℝ) * Real.log (2 * (k : ℝ)) ^ 2 * T.depth) +
      20 * (k : ℝ) * T.depth ≤ 2 * (T.size : ℝ) + (16 * K + 80) * ((k : ℝ) * Real.log k ^ 2 * T.depth)
  nlinarith
