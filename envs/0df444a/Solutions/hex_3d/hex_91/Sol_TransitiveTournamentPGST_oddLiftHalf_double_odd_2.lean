-- Prove2me | solution 2 for TransitiveTournamentPGST.oddLiftHalf_double_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:22:36.444862+00:00
-- url     : https://prove2.me/submissions/4b21492c-4529-498c-80e3-a662464cebe2

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (n d : Nat) (hn : n % 2 = 1) (hd : d % 2 = 1) :
    2 * oddLiftHalf n d = d + n := by
  unfold oddLiftHalf
  have hne : ¬ (d % 2 = 0) := by omega
  simp [hne]
  omega
