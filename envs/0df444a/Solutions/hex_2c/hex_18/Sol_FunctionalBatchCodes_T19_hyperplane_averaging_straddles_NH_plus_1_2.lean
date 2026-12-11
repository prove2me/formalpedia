-- Prove2me | solution 2 for FunctionalBatchCodes.T19_hyperplane_averaging_straddles_NH_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:19:20.363471+00:00
-- url     : https://prove2.me/submissions/b654272d-45cf-4c4a-9d06-03fa52ee345c

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (Ns NH : Nat) (h1 : 1 ≤ NH) (h2 : NH < Ns) :
    Ns * NH < (Ns + 1) * NH ∧ (Ns + 1) * NH < Ns * (NH + 1) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  exact ⟨by omega, by omega⟩
