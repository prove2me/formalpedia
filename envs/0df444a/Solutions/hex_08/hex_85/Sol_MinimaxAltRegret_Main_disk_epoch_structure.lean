-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_epoch_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:28:55.598705+00:00
-- url     : https://prove2.me/submissions/bfcc9775-2a2b-46fc-b0c7-977f5a3da5e2

import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace E2Struct
open MinimaxAltRegret.Main

lemma start_succ (k : ℕ) : diskStart (k+1) = diskStart k + diskLen k + 1 := by
  unfold diskStart; rw [Finset.sum_range_succ]; ring

lemma start_mono {a b : ℕ} (h : a ≤ b) : diskStart a ≤ diskStart b := by
  unfold diskStart
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

lemma le_start (k : ℕ) : k ≤ diskStart k := by
  induction k with
  | zero => simp [diskStart]
  | succ k ih => rw [start_succ]; omega

lemma len_ge (k : ℕ) : 4 ≤ diskLen k := by
  unfold diskLen
  have hd : 0 < diskDelta k := by unfold diskDelta diskScale; positivity
  have hd8 : diskDelta k ≤ 1 / 8 := by
    unfold diskDelta diskScale
    have : ((1:ℝ) / 4096) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  apply Nat.le_floor
  have : 1 / (2 * diskProb k) = (1 + diskDelta k) / (2 * diskDelta k) := by
    unfold diskProb; field_simp
  rw [this, le_div_iff₀ (by positivity)]
  push_cast; nlinarith

end E2Struct

open MinimaxAltRegret.Main E2Struct in
theorem solution :
    (∀ k : ℕ, diskStart (k+1) = diskStart k + diskLen k + 1) ∧
    (∀ k i : ℕ, i ≤ diskLen k → diskEpochOf (diskStart k + i) = k) ∧
    (∀ k : ℕ, 4 ≤ diskLen k) := by
  refine ⟨start_succ, ?_, len_ge⟩
  intro k i hi
  unfold diskEpochOf
  rw [Nat.findGreatest_eq_iff]
  refine ⟨le_trans (le_start k) (Nat.le_add_right _ _), fun _ => Nat.le_add_right _ _, ?_⟩
  intro m hm _ hle
  have h1 := start_mono (Nat.succ_le_of_lt hm)
  rw [start_succ] at h1
  omega
