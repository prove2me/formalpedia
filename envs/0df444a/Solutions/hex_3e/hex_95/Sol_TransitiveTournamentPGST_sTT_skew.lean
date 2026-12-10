-- Prove2me | solution 1 for TransitiveTournamentPGST.sTT_skew
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:19:24.55919+00:00
-- url     : https://prove2.me/submissions/85d2c431-ae22-447d-9b40-ca79dc1d4403

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (i j : Nat) : sTT i j = - sTT j i := by
  unfold sTT
  by_cases h1 : i < j
  · have h2 : ¬ j < i := Nat.not_lt.mpr (Nat.le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · simp [h1, h2]
