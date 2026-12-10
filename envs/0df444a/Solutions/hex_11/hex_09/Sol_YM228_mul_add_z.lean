-- Prove2me | solution 1 for YM228.mul_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:19:39.454262+00:00
-- url     : https://prove2.me/submissions/e612fd90-ced5-43a0-96a0-42778bca0ea4

import Theorems.hex_cc.hex_a6.Thm_YM228_add_assoc_z

open YM228

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => Eq.trans (congrArg (· + a) (solution a b c)) (add_assoc_z (a * b) (a * c) a)
