-- Prove2me | solution 1 for TransitiveTournamentPGST.tt6_ceiling_strictly_below_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:20:45.622771+00:00
-- url     : https://prove2.me/submissions/ce4fe88e-fe60-45f2-8d6e-c30628c5249b

import Mathlib.Tactic

theorem solution :
    (43 * 43 * 129 : Nat) < (1536 - 789) * (1536 - 789) ∧
    (43 * 43 * 129 : Nat) < (1290 - 789) * (1290 - 789) := by norm_num
