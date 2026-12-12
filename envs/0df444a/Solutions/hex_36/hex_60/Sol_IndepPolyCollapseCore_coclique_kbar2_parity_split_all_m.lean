-- Prove2me | solution 1 for IndepPolyCollapseCore.coclique_kbar2_parity_split_all_m
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:10:08.365324+00:00
-- url     : https://prove2.me/submissions/298c9139-1fa0-4df3-9652-9ccb0a3e717e

import Mathlib
theorem aux (m : Nat) (hm : 10 ≤ m) : 2 * ((m + 1) * (3 * m + 4)) < 2 ^ m + m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem solution (m : Nat) (hm : 10 ≤ m) :
    6 * ((m + 1) * (3 * m + 4)) < 3 * (2 ^ m + m) := by
  have := aux m hm; omega
