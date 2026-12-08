-- Prove2me | solution 1 for DominoTilingCore.ipow_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:45:01.567928+00:00
-- url     : https://prove2.me/submissions/c112b6eb-ea27-476d-b88f-8f3ecb314453

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem solution (x : Int) (a b : Nat) : ipow x (a * b) = ipow (ipow x a) b := by
  have hadd : ∀ m n : Nat, ipow x (m + n) = ipow x m * ipow x n := by
    intro m n
    induction n with
    | zero =>
      change ipow x m = ipow x m * 1
      exact (Int.mul_one _).symm
    | succ n ih =>
      change x * ipow x (m + n) = ipow x m * (x * ipow x n)
      rw [ih, ← Int.mul_assoc, Int.mul_comm x (ipow x m), Int.mul_assoc]
  induction b with
  | zero => rfl
  | succ b ih =>
    have hmul : a * (b + 1) = a * b + a := Nat.mul_succ a b
    rw [hmul, hadd, ih]
    change ipow (ipow x a) b * ipow x a = ipow x a * ipow (ipow x a) b
    exact Int.mul_comm _ _
