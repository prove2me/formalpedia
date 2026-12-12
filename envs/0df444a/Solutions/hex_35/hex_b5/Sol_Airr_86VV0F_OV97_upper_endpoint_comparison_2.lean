-- Prove2me | solution 2 for Airr_86VV0F.OV97.upper_endpoint_comparison
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:47:09.892102+00:00
-- url     : https://prove2.me/submissions/b6d3d4e4-c969-48e8-92e5-3f0fd84a1647

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Int) :
    (4 * n - 1) * denU n (n - 2) - 8 * (n - 1) * numU n (n - 2) = n - 10 := by
  unfold denU numU
  have e1 : n + (n - 2) = 2 * n - 2 := by omega
  have e2 : 3 * n + 3 * (n - 2) - 2 = 6 * n - 8 := by omega
  rw [e1, e2]
  have p1 : (2 * n - 2) * (6 * n - 8) + 3 * (n - 2) = 12 * (n * n) - 25 * n + 10 := by
    have c1 : 2 * n * (6 * n) = 12 * (n * n) := by
      have : (2 : Int) * 6 = 12 := rfl; rw [← this]; ac_rfl
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, c1]; omega
  have p2 : (4 * n - 1) * (12 * (n * n) - 25 * n + 10) =
      48 * (n * (n * n)) - 112 * (n * n) + 65 * n - 10 := by
    have c1 : 4 * n * (12 * (n * n)) = 48 * (n * (n * n)) := by
      have : (4 : Int) * 12 = 48 := rfl; rw [← this]; ac_rfl
    have c2 : 4 * n * (25 * n) = 100 * (n * n) := by
      have : (4 : Int) * 25 = 100 := rfl; rw [← this]; ac_rfl
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, c1, c2]; omega
  have p3 : 8 * (n - 1) * (n * (6 * n - 8)) = 48 * (n * (n * n)) - 112 * (n * n) + 64 * n := by
    have q : n * (6 * n - 8) = 6 * (n * n) - 8 * n := by
      have h6 : n * (6 * n) = 6 * (n * n) := by ac_rfl
      rw [Int.mul_sub, h6]; omega
    have c1 : n * (6 * (n * n)) = 6 * (n * (n * n)) := by ac_rfl
    have c2 : n * (8 * n) = 8 * (n * n) := by ac_rfl
    rw [q, Int.mul_assoc 8, Int.sub_mul, Int.one_mul, Int.mul_sub n, c1, c2,
        Int.mul_sub 8, Int.mul_sub 8]; omega
  rw [p1, p2, p3]; omega
