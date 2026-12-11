-- Prove2me | solution 1 for HigherDimSparseRulers.bilinear_cell_ge_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:39:02.232821+00:00
-- url     : https://prove2.me/submissions/c76fd471-034b-4e98-a9e4-eb79733837f6

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution
    (q p1 p2 : Nat) (hp1 : p1 ≤ q) (hp2 : p2 ≤ q)
    (a00 a10 a01 a11 M : Nat)
    (h00 : M ≤ a00) (h10 : M ≤ a10) (h01 : M ≤ a01) (h11 : M ≤ a11) :
    q * q * M ≤
      (q - p1) * (q - p2) * a00 +
      p1 * (q - p2) * a10 +
      (q - p1) * p2 * a01 +
      p1 * p2 * a11 := by
  have h1 : (q - p1) * (q - p2) * M ≤ (q - p1) * (q - p2) * a00 := Nat.mul_le_mul_left _ h00
  have h2 : p1 * (q - p2) * M ≤ p1 * (q - p2) * a10 := Nat.mul_le_mul_left _ h10
  have h3 : (q - p1) * p2 * M ≤ (q - p1) * p2 * a01 := Nat.mul_le_mul_left _ h01
  have h4 : p1 * p2 * M ≤ p1 * p2 * a11 := Nat.mul_le_mul_left _ h11
  have hsum :
      ((q - p1) * (q - p2) + p1 * (q - p2) + (q - p1) * p2 + p1 * p2) * M ≤
      (q - p1) * (q - p2) * a00 + p1 * (q - p2) * a10 +
      (q - p1) * p2 * a01 + p1 * p2 * a11 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  have hpart : (q - p1) * (q - p2) + p1 * (q - p2) + (q - p1) * p2 + p1 * p2 = q * q := by
    have hA : (q - p1) * (q - p2) + p1 * (q - p2) = q * (q - p2) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hp1]
    have hB : (q - p1) * p2 + p1 * p2 = q * p2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hp1]
    have hC : q * (q - p2) + q * p2 = q * q := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hp2]
    omega
  rw [hpart] at hsum
  exact hsum
