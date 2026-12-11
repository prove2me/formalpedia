-- Prove2me | solution 1 for FunctionalBatchCodes.T19_hyperplane_averaging_straddles_NH_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:52.925883+00:00
-- url     : https://prove2.me/submissions/4279d689-db1f-46a5-9802-6d6135b8fd82

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (Ns NH : Nat) (h1 : 1 ≤ NH) (h2 : NH < Ns) :
    Ns * NH < (Ns + 1) * NH ∧ (Ns + 1) * NH < Ns * (NH + 1) := by
  rw [Nat.add_mul, Nat.mul_add]
  generalize Ns * NH = a
  omega
