-- Prove2me | solution 1 for BOLDSelect.Balance.sampleMean_mem
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:17:24.242433+00:00
-- url     : https://prove2.me/submissions/b918643d-8e6f-452e-ac2f-d885e77ee5d8

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (x : Fin M) (S : Set ℝ) (hS : S.OrdConnected) (h0 : θ0 x ∈ S) (hw : ∀ k, w x k ∈ S) (n : ℕ) :
    sampleMean θ0 w xs n x ∈ S := by
  unfold sampleMean
  split_ifs with h
  · exact h0
  · set K := sampleCount xs n x
    have hK : 0 < K := Nat.pos_of_ne_zero h
    -- min and max of the first K samples
    obtain ⟨i, hi, hmin⟩ := (Finset.range K).exists_min_image (w x) ⟨0, by simpa using hK⟩
    obtain ⟨j, hj, hmax⟩ := (Finset.range K).exists_max_image (w x) ⟨0, by simpa using hK⟩
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    apply hS.out (hw i) (hw j)
    constructor
    · rw [le_div_iff₀ hKr]
      calc w x i * K = ∑ _k ∈ Finset.range K, w x i := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun k hk => hmin k hk
    · rw [div_le_iff₀ hKr]
      calc ∑ k ∈ Finset.range K, w x k ≤ ∑ _k ∈ Finset.range K, w x j :=
            Finset.sum_le_sum fun k hk => hmax k hk
        _ = w x j * K := by simp [mul_comm]
