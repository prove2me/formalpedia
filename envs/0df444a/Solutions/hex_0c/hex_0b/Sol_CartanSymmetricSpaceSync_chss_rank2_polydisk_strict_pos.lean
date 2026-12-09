-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_rank2_polydisk_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:36:45.67193+00:00
-- url     : https://prove2.me/submissions/563d65bf-25a3-40e7-8923-9d521fe93ea6

import Theorems.hex_33.hex_f8.Thm_CartanSymmetricSpaceSync_fourth_nonneg
import Theorems.hex_78.hex_82.Thm_CartanSymmetricSpaceSync_fourth_pos_of_ne_zero
import Theorems.hex_96.hex_ab.Thm_CartanSymmetricSpaceSync_sq_nonneg

open CartanSymmetricSpaceSync

theorem solution
    (s1 s2 a : Int) (ha : 0 ≤ a) (hne : s1 ≠ 0 ∨ s2 ≠ 0) :
    0 < 8 * ((s1 * s1) * (s1 * s1)) + 8 * ((s2 * s2) * (s2 * s2)) +
        8 * a * ((s1 * s1) * (s2 * s2)) := by
  have h1 : 0 ≤ (s1 * s1) * (s1 * s1) := fourth_nonneg s1
  have h2 : 0 ≤ (s2 * s2) * (s2 * s2) := fourth_nonneg s2
  have hc : 0 ≤ 8 * a * ((s1 * s1) * (s2 * s2)) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) ha) (Int.mul_nonneg (sq_nonneg s1) (sq_nonneg s2))
  rcases hne with hne1 | hne2
  · have hp1 : 0 < (s1 * s1) * (s1 * s1) := fourth_pos_of_ne_zero hne1
    omega
  · have hp2 : 0 < (s2 * s2) * (s2 * s2) := fourth_pos_of_ne_zero hne2
    omega
