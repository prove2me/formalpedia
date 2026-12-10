-- Prove2me | solution 2 for TransitiveTournamentPGST.tt6_ceiling_strictly_below_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:24:21.989311+00:00
-- url     : https://prove2.me/submissions/043ebf63-5364-4a12-97ff-e8c3e066f8c3

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution :
    (43 * 43 * 129 : Nat) < (1536 - 789) * (1536 - 789) ∧
    (43 * 43 * 129 : Nat) < (1290 - 789) * (1290 - 789) := by
  decide
