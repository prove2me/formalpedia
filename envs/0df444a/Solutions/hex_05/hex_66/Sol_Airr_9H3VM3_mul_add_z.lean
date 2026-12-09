-- Prove2me | solution 1 for Airr_9H3VM3.mul_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:58:30.399953+00:00
-- url     : https://prove2.me/submissions/33c56b62-b737-48e4-ae74-5ee7766dad40

import Theorems.hex_48.hex_f8.Thm_Airr_9H3VM3_add_assoc_z

open Airr_9H3VM3

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    calc
      a * (b + (k + 1)) = a * (b + k) + a := rfl
      _ = (a * b + a * k) + a := congrArg (· + a) ih
      _ = a * b + (a * k + a) := add_assoc_z (a * b) (a * k) a
