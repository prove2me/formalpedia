-- Prove2me | solution 1 for TwoTorsionPyramidsAndP5P6Core.linear_plus_rem_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:55:18.017709+00:00
-- url     : https://prove2.me/submissions/9302ce86-b51f-47e3-a0c2-8b368a709de7

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem solution (a : Int) (M r : Nat) (hr1 : 1 ≤ r) (hrM : r < M) :
    a * (M : Int) + (r : Int) ≠ 0 := by
  intro h
  cases a with
  | ofNat n =>
    have hnn : (0 : Int) ≤ (Int.ofNat n) * (M : Int) := by
      have : (Int.ofNat n) * (M : Int) = ((n * M : Nat) : Int) := rfl
      omega
    omega
  | negSucc n =>
    have hmul : Int.negSucc n * (M : Int) = -(((n + 1) * M : Nat) : Int) := by
      rw [Int.negSucc_eq]
      have hcast : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
      rw [hcast, Int.neg_mul]
      rfl
    have hle : M ≤ (n + 1) * M := by
      have h1 : 1 * M ≤ (n + 1) * M := Nat.mul_le_mul_right M (Nat.succ_pos n)
      simpa using h1
    omega
