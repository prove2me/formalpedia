-- Prove2me | solution 2 for ImmanantMatching.weight2_tilde_disc_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:57:41.191982+00:00
-- url     : https://prove2.me/submissions/97ea2363-0f96-47f9-8720-76bdd1dc6581

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_61.hex_ef.Thm_ImmanantMatching_coreSize_double

open ImmanantMatching

theorem solution (s : Nat) (hs : s ≥ 1) :
    let n := coreSize s + 4
    let m := n / 2
    m * (2 * s - 1) * (n - 2) * (n - 3) < (m - 1) * (2 * s + 1) * n * (n - 1) := by
  intro n m
  have hc := coreSize_double s
  have hn : n ≥ 5 := by
    have h1 : s * (s + 1) ≥ 1 * 2 := Nat.mul_le_mul hs (by omega)
    omega
  have hm : m ≥ 2 := by omega
  have hfrac : m * (n - 2) * (n - 3) < (m - 1) * n * (n - 1) := by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hn_eq : n = 2 * m := by omega
      have hpos : m * (m - 1) ≥ 1 := Nat.mul_le_mul (show 1 ≤ m by omega) (show 1 ≤ m - 1 by omega)
      have hL : m * (2 * m - 2) * (2 * m - 3) = 2 * (m * (m - 1)) * (2 * m - 3) := by grind
      have hR : (m - 1) * (2 * m) * (2 * m - 1) = 2 * (m * (m - 1)) * (2 * m - 1) := by grind
      rw [hn_eq, hL, hR]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    · have hn_eq : n = 2 * m + 1 := by omega
      have hpos : m * (m - 1) ≥ 1 := Nat.mul_le_mul (show 1 ≤ m by omega) (show 1 ≤ m - 1 by omega)
      have hL : m * (2 * m + 1 - 2) * (2 * m + 1 - 3) = 2 * (m * (m - 1)) * (2 * m - 1) := by grind
      have hR : (m - 1) * (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (m - 1)) * (2 * m + 1) := by grind
      rw [hn_eq, hL, hR]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt1 : m * (n - 2) * (n - 3) * (2 * s - 1) < (m - 1) * n * (n - 1) * (2 * s - 1) :=
    Nat.mul_lt_mul_of_pos_right hfrac (by omega)
  have hlt2 : (m - 1) * n * (n - 1) * (2 * s - 1) < (m - 1) * n * (n - 1) * (2 * s + 1) := by
    have h1 : (m - 1) * n ≥ 1 * 5 := Nat.mul_le_mul (by omega) hn
    have h2 : (m - 1) * n * (n - 1) ≥ 5 * 4 := Nat.mul_le_mul h1 (by omega)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hL : m * (2 * s - 1) * (n - 2) * (n - 3) = m * (n - 2) * (n - 3) * (2 * s - 1) := by grind
  have hR : (m - 1) * (2 * s + 1) * n * (n - 1) = (m - 1) * n * (n - 1) * (2 * s + 1) := by grind
  omega
