-- Prove2me | solution 1 for D4TrialityDuality.k_projection_rev_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:16:09.612198+00:00
-- url     : https://prove2.me/submissions/0aa2008c-d6b7-46aa-a3db-6d610e7381c4

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N
import Theorems.hex_3a.hex_21.Thm_D4TrialityDuality_nat_cauchy_schwarz

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution :
    ∀ rs : List Nat,
      2 * sumPrefixSqRev rs ≤ rs.length * (rs.length + 1) * sumSq rs
  | [] => by simp [sumPrefixSqRev, sumSq]
  | v :: xs => by
    have ih := solution xs
    have hcs := nat_cauchy_schwarz (v :: xs)
    simp only [sumLin, sumSq, List.length_cons] at hcs
    simp only [sumPrefixSqRev, sumSq, List.length_cons]
    let k := xs.length
    have hsum_le : sumSq xs ≤ v * v + sumSq xs := Nat.le_add_left _ _
    have hstep1 : 2 * sumPrefixSqRev xs ≤ k * (k + 1) * (v * v + sumSq xs) :=
      Nat.le_trans ih (Nat.mul_le_mul_left (k * (k + 1)) hsum_le)
    have hstep2 :
        2 * ((v + sumLin xs) * (v + sumLin xs)) ≤ 2 * (k + 1) * (v * v + sumSq xs) := by
      have hm := Nat.mul_le_mul_left 2 hcs
      have e : 2 * ((k + 1) * (v * v + sumSq xs)) = 2 * (k + 1) * (v * v + sumSq xs) := by ac_rfl
      rw [e] at hm
      exact hm
    have hlhs :
        2 * ((v + sumLin xs) * (v + sumLin xs) + sumPrefixSqRev xs) =
        2 * sumPrefixSqRev xs + 2 * ((v + sumLin xs) * (v + sumLin xs)) := by
      rw [Nat.mul_add, Nat.add_comm]
    have hrhs :
        (k + 1) * (k + 1 + 1) * (v * v + sumSq xs) =
        k * (k + 1) * (v * v + sumSq xs) + 2 * (k + 1) * (v * v + sumSq xs) := by
      have hpoly : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      rw [hpoly, Nat.add_mul]
    rw [hlhs, hrhs]
    exact Nat.add_le_add hstep1 hstep2
