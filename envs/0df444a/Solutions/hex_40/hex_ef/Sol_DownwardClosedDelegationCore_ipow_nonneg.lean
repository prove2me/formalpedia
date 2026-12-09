-- Prove2me | solution 1 for DownwardClosedDelegationCore.ipow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:57:49.520496+00:00
-- url     : https://prove2.me/submissions/5384eebc-29aa-4e5a-9dba-b62a6e3f1d6a

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ ipow x n := by
  induction n with
  | zero => unfold ipow; omega
  | succ n ih => unfold ipow; exact Int.mul_nonneg hx ih
