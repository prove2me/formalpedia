-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.lattice_tile_outer_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:03:39.287586+00:00
-- url     : https://prove2.me/submissions/69bcb834-6a89-45bb-9b7c-cc299219fa8e

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_d4.hex_f1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_cauchy_schwarz_2d
import Theorems.hex_25.hex_41.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_int_sq_nonneg

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b x y q R2 : Int) (hq : 0 < q) (hR : 0 ≤ R2)
    (hin : a * a + b * b ≤ R2)
    (hx : -(q) ≤ 2 * x - 2 * a * q ∧ 2 * x - 2 * a * q ≤ q)
    (hy : -(q) ≤ 2 * y - 2 * b * q ∧ 2 * y - 2 * b * q ≤ q) :
    let D := 2 * (x * x + y * y) - (2 * R2 + 1) * (q * q)
    D ≤ 0 ∨ D * D ≤ 8 * R2 * (q * q) * (q * q) := by
  let dx := 2 * x - 2 * a * q
  let dy := 2 * y - 2 * b * q
  have hdx2 : dx * dx ≤ q * q := by
    have h1 : 0 ≤ (q - dx) * (q + dx) := Int.mul_nonneg (by omega) (by omega)
    have hid : (q - dx) * (q + dx) = q * q - dx * dx := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q dx]; omega
    omega
  have hdy2 : dy * dy ≤ q * q := by
    have h1 : 0 ≤ (q - dy) * (q + dy) := Int.mul_nonneg (by omega) (by omega)
    have hid : (q - dy) * (q + dy) = q * q - dy * dy := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q dy]; omega
    omega
  have hexp : 4 * (x * x + y * y) =
      4 * (a * a + b * b) * (q * q) + 4 * q * (a * dx + b * dy) + (dx * dx + dy * dy) := by
    have hx' : 2 * x = 2 * a * q + dx := by omega
    have hy' : 2 * y = 2 * b * q + dy := by omega
    have h1 : (2 * x) * (2 * x) = 4 * (x * x) := by
      calc (2 * x) * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
        _ = 4 * (x * x) := rfl
    have h2 : (2 * y) * (2 * y) = 4 * (y * y) := by
      calc (2 * y) * (2 * y) = (2 * 2) * (y * y) := by ac_rfl
        _ = 4 * (y * y) := rfl
    have h3 : (2 * a * q + dx) * (2 * a * q + dx) =
        4 * (a * a) * (q * q) + 4 * q * (a * dx) + dx * dx := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : 2 * a * q * (2 * a * q) = 4 * (a * a) * (q * q) := by
        calc 2 * a * q * (2 * a * q) = (2 * 2) * (a * a) * (q * q) := by ac_rfl
          _ = 4 * (a * a) * (q * q) := rfl
      have p2 : 2 * a * q * dx = 2 * (q * (a * dx)) := by ac_rfl
      have p3 : dx * (2 * a * q) = 2 * (q * (a * dx)) := by ac_rfl
      have p4 : 4 * q * (a * dx) = 4 * (q * (a * dx)) := by ac_rfl
      rw [p1, p2, p3, p4]; omega
    have h4 : (2 * b * q + dy) * (2 * b * q + dy) =
        4 * (b * b) * (q * q) + 4 * q * (b * dy) + dy * dy := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : 2 * b * q * (2 * b * q) = 4 * (b * b) * (q * q) := by
        calc 2 * b * q * (2 * b * q) = (2 * 2) * (b * b) * (q * q) := by ac_rfl
          _ = 4 * (b * b) * (q * q) := rfl
      have p2 : 2 * b * q * dy = 2 * (q * (b * dy)) := by ac_rfl
      have p3 : dy * (2 * b * q) = 2 * (q * (b * dy)) := by ac_rfl
      have p4 : 4 * q * (b * dy) = 4 * (q * (b * dy)) := by ac_rfl
      rw [p1, p2, p3, p4]; omega
    rw [Int.mul_add, ← h1, ← h2, hx', hy', h3, h4]
    rw [Int.mul_add, Int.add_mul, Int.mul_add (4 * q)]
    omega
  dsimp only
  let D := 2 * (x * x + y * y) - (2 * R2 + 1) * (q * q)
  by_cases hD : D ≤ 0
  · exact Or.inl hD
  · right
    have hD_pos : 0 < D := by omega
    have hq2 : 0 ≤ q * q := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq)
    have hle_ab : 4 * (a * a + b * b) * (q * q) ≤ 4 * R2 * (q * q) := by
      have := Int.mul_le_mul_of_nonneg_left hin (show (0 : Int) ≤ 4 by omega)
      exact Int.mul_le_mul_of_nonneg_right this hq2
    have h2D : 2 * D ≤ 4 * q * (a * dx + b * dy) := by
      have h1 : 2 * D = 4 * (x * x + y * y) - 4 * R2 * (q * q) - 2 * (q * q) := by
        change 2 * (2 * (x * x + y * y) - (2 * R2 + 1) * (q * q)) = _
        have p1 : 2 * (2 * (x * x + y * y)) = 4 * (x * x + y * y) := by
          calc 2 * (2 * (x * x + y * y)) = (2 * 2) * (x * x + y * y) := by ac_rfl
            _ = 4 * (x * x + y * y) := rfl
        have p2 : 2 * ((2 * R2 + 1) * (q * q)) = 4 * R2 * (q * q) + 2 * (q * q) := by
          rw [Int.add_mul, Int.one_mul, Int.mul_add]
          have : 2 * (2 * R2 * (q * q)) = 4 * R2 * (q * q) := by
            calc 2 * (2 * R2 * (q * q)) = (2 * 2) * R2 * (q * q) := by ac_rfl
              _ = 4 * R2 * (q * q) := rfl
          rw [this]
        rw [Int.mul_sub, p1, p2]
        omega
      omega
    have hD_le : D ≤ 2 * q * (a * dx + b * dy) := by
      have h42 : 4 * q * (a * dx + b * dy) = 2 * (2 * q * (a * dx + b * dy)) := by
        calc 4 * q * (a * dx + b * dy) = (2 * 2) * q * (a * dx + b * dy) := rfl
          _ = 2 * (2 * q * (a * dx + b * dy)) := by ac_rfl
      omega
    have hD2 : D * D ≤ (2 * q * (a * dx + b * dy)) * (2 * q * (a * dx + b * dy)) :=
      Int.mul_le_mul hD_le hD_le (Int.le_of_lt hD_pos) (Int.le_trans (Int.le_of_lt hD_pos) hD_le)
    have hcs := cauchy_schwarz_2d a b dx dy
    have hcs2 : (a * dx + b * dy) * (a * dx + b * dy) ≤ R2 * (2 * (q * q)) := by
      have h1 : (a * a + b * b) * (dx * dx + dy * dy) ≤ R2 * (2 * (q * q)) :=
        Int.mul_le_mul hin (by omega) (Int.add_nonneg (int_sq_nonneg dx) (int_sq_nonneg dy)) hR
      exact Int.le_trans hcs h1
    have hrhs : (2 * q * (a * dx + b * dy)) * (2 * q * (a * dx + b * dy)) =
        4 * (q * q) * ((a * dx + b * dy) * (a * dx + b * dy)) := by
      calc (2 * q * (a * dx + b * dy)) * (2 * q * (a * dx + b * dy))
          = (2 * 2) * (q * q) * ((a * dx + b * dy) * (a * dx + b * dy)) := by ac_rfl
        _ = 4 * (q * q) * ((a * dx + b * dy) * (a * dx + b * dy)) := rfl
    have hfinal : 4 * (q * q) * ((a * dx + b * dy) * (a * dx + b * dy)) ≤
        8 * R2 * (q * q) * (q * q) := by
      have h4q : 0 ≤ 4 * (q * q) := Int.mul_nonneg (by omega) hq2
      have hmul := Int.mul_le_mul_of_nonneg_left hcs2 h4q
      have heq : 4 * (q * q) * (R2 * (2 * (q * q))) = 8 * R2 * (q * q) * (q * q) := by
        calc 4 * (q * q) * (R2 * (2 * (q * q))) = (4 * 2) * R2 * (q * q) * (q * q) := by ac_rfl
          _ = 8 * R2 * (q * q) * (q * q) := rfl
      rw [heq] at hmul
      exact hmul
    rw [hrhs] at hD2
    exact Int.le_trans hD2 hfinal
