-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_2_clique_threshold_ge6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:32:14.531929+00:00
-- url     : https://prove2.me/submissions/50ef2388-7951-433d-afe1-387b5418f18e

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open CriticalSparseQ2

theorem solution (n s : Nat) (hn : 6 ≤ n)
    (hedge : s * (s - 1) ≤ 2 * (n - 2)) : 2 * s ≤ n := by
  by_contra h
  rw [Nat.not_le] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases s with _ | s
  · omega
  · simp only [Nat.add_sub_cancel] at hedge
    have hs : 3 ≤ s + 1 := by omega
    have hm : m < 2 * s := by omega
    nlinarith
