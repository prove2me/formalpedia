-- Prove2me | solution 2 for TransitiveTournamentPGST.drt_peak_strictly_less_than_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:24:44.752605+00:00
-- url     : https://prove2.me/submissions/f72baf3e-7eeb-4d2c-ae80-8fd7dc7aea6a

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (n : Nat) (hn : n ≥ 4) :
    n + 1 < (n - 1) * (n - 1) := by
  have hk : n = (n - 4) + 4 := by omega
  generalize n - 4 = k at hk
  subst hk
  have hexp : (k + 4 - 1) * (k + 4 - 1) = k * k + 6 * k + 9 := by
    have h1 : k + 4 - 1 = k + 3 := by omega
    rw [h1]
    calc (k + 3) * (k + 3) = k * (k + 3) + 3 * (k + 3) := Nat.add_mul k 3 (k + 3)
    _ = (k * k + k * 3) + (3 * k + 9) := by rw [Nat.mul_add, Nat.mul_add]
    _ = k * k + 6 * k + 9 := by omega
  rw [hexp]
  omega
