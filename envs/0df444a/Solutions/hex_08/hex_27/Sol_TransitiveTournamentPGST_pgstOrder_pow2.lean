-- Prove2me | solution 1 for TransitiveTournamentPGST.pgstOrder_pow2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:22:40.279943+00:00
-- url     : https://prove2.me/submissions/981b4127-2c39-489d-85a4-7a97b7039299

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST
theorem solution (a : Nat) : pgstOrderFromOddPrimes (2 ^ a) [] = 2 ^ a := by
  simp [pgstOrderFromOddPrimes, listGcd]
