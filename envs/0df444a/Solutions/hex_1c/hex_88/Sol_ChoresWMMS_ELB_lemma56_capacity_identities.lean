-- Prove2me | solution 1 for ChoresWMMS.ELB.lemma56_capacity_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:45:27.64425+00:00
-- url     : https://prove2.me/submissions/f6fc6d67-b921-4fea-8b99-94275e68d748

import Theorems.hex_8a.hex_21.Thm_ChoresWMMS_ELB_group_weight_identities

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 1 ≤ t) (K : ℕ) (a : ℕ) (ha : 1 ≤ a) (x : Node K)
    (hx : (x.1 : ℕ) = a + t - 1) :
    weight t x = g t ^ (t - 1) * g t ^ (a - 1) / 2 ^ (a + t - 1) ∧
      ∑ y ∈ univ.filter (fun y : Node K => (y.1 : ℕ) < a + t - 1), weight t y =
        t * (g t ^ (t - 1) * g t ^ (a - 1)) := by
  have hb0 : (x.1 : ℕ) ≠ 0 := by omega
  have hw : weight t x = g t ^ ((x.1 : ℕ) - 1) / 2 ^ (x.1 : ℕ) := by
    unfold weight; rw [if_neg hb0]
  refine ⟨?_, ?_⟩
  · rw [hw, hx, ← pow_add]; congr 2; omega
  · have := (group_weight_identities t ht K (a + t - 1) (by omega) (by omega)).1
    rw [this, ← pow_add]; congr 2; omega
