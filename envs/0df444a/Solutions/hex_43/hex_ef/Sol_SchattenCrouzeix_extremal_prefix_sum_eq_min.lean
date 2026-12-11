-- Prove2me | solution 1 for SchattenCrouzeix.extremal_prefix_sum_eq_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:45:31.958064+00:00
-- url     : https://prove2.me/submissions/94e001b0-dc86-4e13-a685-7ea3806ef057

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (n k : Nat) :
    extremalPrefixSum n k = min (2 * k) n := by
  unfold extremalPrefixSum
  dsimp only
  split
  · omega
  · split <;> omega
