-- Prove2me | solution 1 for D4TrialityDuality.nat_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:14:45.797805+00:00
-- url     : https://prove2.me/submissions/8ab37ad7-36ba-4fd5-bfb4-83f16cb2d4dd

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N
import Theorems.hex_a4.hex_36.Thm_D4TrialityDuality_two_mul_le_sq_add_sq

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution :
    ∀ us : List Nat, sumLin us * sumLin us ≤ us.length * sumSq us
  | [] => by simp [sumLin, sumSq]
  | u :: us => by
    have ih := solution us
    cases us with
    | nil =>
      simp [sumLin, sumSq]
    | cons v rest =>
      let tail := v :: rest
      let m := rest.length
      have hn_pos : 0 < m + 1 := Nat.succ_pos m
      have h2us : 2 * ((m + 1) * u) * sumLin tail ≤
          ((m + 1) * u) * ((m + 1) * u) + sumLin tail * sumLin tail :=
        two_mul_le_sq_add_sq ((m + 1) * u) (sumLin tail)
      have hscaled :
          (m + 1) * (2 * u * sumLin tail) ≤ (m + 1) * ((m + 1) * (u * u) + sumSq tail) := by
        have e1 : (m + 1) * (2 * u * sumLin tail) = 2 * ((m + 1) * u) * sumLin tail := by ac_rfl
        have e2 : (m + 1) * ((m + 1) * (u * u)) = ((m + 1) * u) * ((m + 1) * u) := by ac_rfl
        rw [e1, Nat.mul_add, e2]
        have hih' : sumLin tail * sumLin tail ≤ (m + 1) * sumSq tail := ih
        exact Nat.le_trans h2us (Nat.add_le_add_left hih' _)
      have h2us_final : 2 * u * sumLin tail ≤ (m + 1) * (u * u) + sumSq tail :=
        Nat.le_of_mul_le_mul_left hscaled hn_pos
      have hlhs :
          (u + sumLin tail) * (u + sumLin tail) =
          u * u + 2 * u * sumLin tail + sumLin tail * sumLin tail := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumLin tail) u, Nat.two_mul, Nat.add_mul]
        omega
      have hrhs :
          (m + 1 + 1) * (u * u + sumSq tail) =
          u * u + ((m + 1) * (u * u) + sumSq tail) + (m + 1) * sumSq tail := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega
      change (u + sumLin tail) * (u + sumLin tail) ≤ (m + 1 + 1) * (u * u + sumSq tail)
      rw [hlhs, hrhs]
      have hih' : sumLin tail * sumLin tail ≤ (m + 1) * sumSq tail := ih
      have h1 : u * u + 2 * u * sumLin tail ≤ u * u + ((m + 1) * (u * u) + sumSq tail) :=
        Nat.add_le_add_left h2us_final _
      exact Nat.add_le_add h1 hih'
