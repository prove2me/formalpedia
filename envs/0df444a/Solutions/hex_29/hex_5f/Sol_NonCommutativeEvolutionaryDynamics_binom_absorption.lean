-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.binom_absorption
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:49:58.929251+00:00
-- url     : https://prove2.me/submissions/ced687e0-d30f-47aa-8088-592c8d0e70b1

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES
import Theorems.hex_96.hex_41.Thm_NonCommutativeEvolutionaryDynamics_binom_one

open NonCommutativeEvolutionaryDynamics

theorem solution : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
      have h1 : binom (n + 2) 1 = n + 2 := binom_one (n + 2)
      have h0 : binom (n + 1) 0 = 1 := rfl
      rw [Nat.one_mul, h0, Nat.mul_one]
      exact h1
  | n + 1, k + 1 => by
      have ih1 := solution n k
      have ih2 := solution n (k + 1)
      have hstep : binom (n + 2) (k + 2) = binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
      rw [hstep, Nat.mul_add]
      have hlin : (k + 2) * binom (n + 1) (k + 1)
          = (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        have hs : k + 2 = (k + 1) + 1 := rfl
        rw [hs, Nat.add_mul, Nat.one_mul]
      rw [hlin, ih1, ih2]
      have hstep2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      have hlin2 : (n + 2) * binom (n + 1) (k + 1)
          = (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        have hs : n + 2 = (n + 1) + 1 := rfl
        rw [hs, Nat.add_mul, Nat.one_mul]
      rw [hlin2, hstep2, Nat.mul_add]
      omega
