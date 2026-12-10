-- Prove2me | solution 1 for TransitiveTournamentPGST.oddLiftHalf_double_odd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T03:22:18.324596+00:00
-- url     : https://prove2.me/submissions/56ae3bbc-733b-496f-a1ea-95e36245a332

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST
theorem solution (n d : Nat) (hn : n % 2 = 1) (hd : d % 2 = 1) :
    2 * oddLiftHalf n d = d + n := by
  unfold oddLiftHalf
  rw [if_neg (by omega)]
  omega
