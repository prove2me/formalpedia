-- Prove2me | solution 1 for OpenAISunflowersSharpExt.binom_absorption
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:08:58.036608+00:00
-- url     : https://prove2.me/submissions/15521b0a-6570-46cc-b26d-7b41732b3593

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (n k : Nat) :
    (k + 1) * binomNat (n + 1) (k + 1) = (n + 1) * binomNat n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      change (k' + 2) * (0 + 0) = 1 * 0
      omega
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : binomNat (n + 1) 1 = n + 1 := by
        clear ih
        induction n with
        | zero => rfl
        | succ m ihm =>
          change 1 + binomNat (m + 1) 1 = m + 2
          omega
      change 1 * (1 + binomNat (n + 1) 1) = (n + 2) * 1
      omega
    | succ k' =>
      have hstep : binomNat (n + 2) (k' + 2) = binomNat (n + 1) (k' + 1) + binomNat (n + 1) (k' + 2) := rfl
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have h3 : binomNat (n + 1) (k' + 1) = binomNat n k' + binomNat n (k' + 1) := rfl
      rw [hstep, Nat.mul_add, h2]
      have hlhs : (k' + 2) * binomNat (n + 1) (k' + 1) = (k' + 1) * binomNat (n + 1) (k' + 1) + binomNat (n + 1) (k' + 1) := by
        rw [Nat.succ_mul]
      rw [hlhs, h1]
      have hrhs : (n + 2) * binomNat (n + 1) (k' + 1) = (n + 1) * binomNat (n + 1) (k' + 1) + binomNat (n + 1) (k' + 1) := by
        rw [Nat.succ_mul]
      rw [hrhs, h3, Nat.mul_add (n + 1)]
      omega
