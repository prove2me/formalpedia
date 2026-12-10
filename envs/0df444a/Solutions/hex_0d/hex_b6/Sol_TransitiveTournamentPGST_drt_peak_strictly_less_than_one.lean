-- Prove2me | solution 1 for TransitiveTournamentPGST.drt_peak_strictly_less_than_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:19:57.741274+00:00
-- url     : https://prove2.me/submissions/612981e4-4634-46d2-b8b7-d689bbc319ca

import Mathlib.Tactic

theorem solution (n : Nat) (hn : n ≥ 4) :
    n + 1 < (n - 1) * (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have : 4 + m - 1 = m + 3 := by omega
  rw [this]
  nlinarith
