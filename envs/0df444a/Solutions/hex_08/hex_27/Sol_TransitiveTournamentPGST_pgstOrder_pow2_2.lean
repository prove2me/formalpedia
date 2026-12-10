-- Prove2me | solution 2 for TransitiveTournamentPGST.pgstOrder_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:23:09.51601+00:00
-- url     : https://prove2.me/submissions/bcf58ba6-74a9-4b4d-a689-397707444ab4

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (a : Nat) : pgstOrderFromOddPrimes (2 ^ a) [] = 2 ^ a := by
  unfold pgstOrderFromOddPrimes listGcd
  simp
