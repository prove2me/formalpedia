-- Prove2me | solution 3 for HadamardRenyiCore.landau_pollak_bernstein_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:04:10.32037+00:00
-- url     : https://prove2.me/submissions/7c24e1cd-4ef7-4e62-b1eb-b07b5e25c537

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_40.hex_a9.Thm_HadamardRenyiCore_mul_swap_mid

open HadamardRenyiCore

theorem solution (s k d : Int) :
    let v := d - k
    let a0 := 4 * (s * s * s) + 20 * (s * s) + 16 * s - 8
    let a1 := -6 * (s * s * s) - 18 * (s * s) - 8 * s + 16
    let a2 := 4 * (s * s * s) + 4 * (s * s) - 8
    let a3 := -(s * s * s) + s * s
    3 * (a0 * (d * d * d) + a1 * (k * d * d) + a2 * (k * k * d) + a3 * (k * k * k)) =
      bernB0 s * (v * v * v)
      + 3 * bernB1 s * (k * v * v)
      + 3 * bernB2 s * (k * k * v)
      + bernB3 s * (k * k * k) := by
  dsimp only
  unfold bernB0 bernB1 bernB2 bernB3
  have hgen : ∀ (A0 A1 A2 A3 : Int),
      3 * (A0 * (d * d * d) + A1 * (k * d * d) + A2 * (k * k * d) + A3 * (k * k * k)) =
        (3 * A0) * ((d - k) * (d - k) * (d - k))
        + 3 * (3 * A0 + A1) * (k * (d - k) * (d - k))
        + 3 * (3 * A0 + 2 * A1 + A2) * (k * k * (d - k))
        + (3 * (A0 + A1 + A2 + A3)) * (k * k * k) := by
    intro A0 A1 A2 A3
    have hdk2 : (d - k) * (d - k) = d * d - 2 * (k * d) + k * k := by
      rw [expand_sq_sub d k, Int.mul_comm d k]
    have hdk3 : (d - k) * (d - k) * (d - k) =
        d * d * d - 3 * (k * d * d) + 3 * (k * k * d) - k * k * k := by
      rw [hdk2, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
      have c1 : 2 * (k * d) * d = 2 * (k * d * d) := Int.mul_assoc 2 (k * d) d
      have c2 : d * d * k = k * d * d := by
        rw [Int.mul_comm (d * d) k, ← Int.mul_assoc k d d]
      have c3 : 2 * (k * d) * k = 2 * (k * k * d) := by
        rw [Int.mul_assoc 2 (k * d) k, Int.mul_assoc k d k, Int.mul_comm d k, ← Int.mul_assoc k k d]
      rw [c1, c2, c3]; omega
    have hkdk2 : k * (d - k) * (d - k) = k * d * d - 2 * (k * k * d) + k * k * k := by
      rw [Int.mul_assoc k (d - k) (d - k), hdk2, Int.mul_add, Int.mul_sub]
      have c1 : k * (d * d) = k * d * d := (Int.mul_assoc k d d).symm
      have c2 : k * (2 * (k * d)) = 2 * (k * k * d) := by
        rw [Int.mul_left_comm k 2 (k * d), ← Int.mul_assoc k k d]
      have c3 : k * (k * k) = k * k * k := (Int.mul_assoc k k k).symm
      rw [c1, c2, c3]
    have hk2dk : k * k * (d - k) = k * k * d - k * k * k := Int.mul_sub (k * k) d k
    rw [hdk3, hkdk2, hk2dk]
    have r1 : (3 * A0) * (d * d * d - 3 * (k * d * d) + 3 * (k * k * d) - k * k * k) =
        3 * (A0 * (d * d * d)) - 9 * (A0 * (k * d * d)) + 9 * (A0 * (k * k * d)) - 3 * (A0 * (k * k * k)) := by
      simp only [Int.mul_add, Int.mul_sub]
      have p1 : (3 * A0) * (d * d * d) = 3 * (A0 * (d * d * d)) := Int.mul_assoc 3 A0 _
      have p2 : (3 * A0) * (3 * (k * d * d)) = 9 * (A0 * (k * d * d)) := by
        calc (3 * A0) * (3 * (k * d * d)) = (3 * 3) * (A0 * (k * d * d)) := mul_swap_mid 3 A0 3 _
          _ = 9 * (A0 * (k * d * d)) := rfl
      have p3 : (3 * A0) * (3 * (k * k * d)) = 9 * (A0 * (k * k * d)) := by
        calc (3 * A0) * (3 * (k * k * d)) = (3 * 3) * (A0 * (k * k * d)) := mul_swap_mid 3 A0 3 _
          _ = 9 * (A0 * (k * k * d)) := rfl
      have p4 : (3 * A0) * (k * k * k) = 3 * (A0 * (k * k * k)) := Int.mul_assoc 3 A0 _
      rw [p1, p2, p3, p4]
    have r2 : 3 * (3 * A0 + A1) * (k * d * d - 2 * (k * k * d) + k * k * k) =
        9 * (A0 * (k * d * d)) + 3 * (A1 * (k * d * d))
        - 18 * (A0 * (k * k * d)) - 6 * (A1 * (k * k * d))
        + 9 * (A0 * (k * k * k)) + 3 * (A1 * (k * k * k)) := by
      have hc : 3 * (3 * A0 + A1) = 9 * A0 + 3 * A1 := by
        rw [Int.mul_add, ← Int.mul_assoc 3 3 A0]; rfl
      rw [hc]
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
      have q1 : (9 * A0) * (k * d * d) = 9 * (A0 * (k * d * d)) := Int.mul_assoc 9 A0 _
      have q2 : (3 * A1) * (k * d * d) = 3 * (A1 * (k * d * d)) := Int.mul_assoc 3 A1 _
      have q3 : (9 * A0) * (2 * (k * k * d)) = 18 * (A0 * (k * k * d)) := by
        calc (9 * A0) * (2 * (k * k * d)) = (9 * 2) * (A0 * (k * k * d)) := mul_swap_mid 9 A0 2 _
          _ = 18 * (A0 * (k * k * d)) := rfl
      have q4 : (3 * A1) * (2 * (k * k * d)) = 6 * (A1 * (k * k * d)) := by
        calc (3 * A1) * (2 * (k * k * d)) = (3 * 2) * (A1 * (k * k * d)) := mul_swap_mid 3 A1 2 _
          _ = 6 * (A1 * (k * k * d)) := rfl
      have q5 : (9 * A0) * (k * k * k) = 9 * (A0 * (k * k * k)) := Int.mul_assoc 9 A0 _
      have q6 : (3 * A1) * (k * k * k) = 3 * (A1 * (k * k * k)) := Int.mul_assoc 3 A1 _
      rw [q1, q2, q3, q4, q5, q6]; omega
    have r3 : 3 * (3 * A0 + 2 * A1 + A2) * (k * k * d - k * k * k) =
        9 * (A0 * (k * k * d)) + 6 * (A1 * (k * k * d)) + 3 * (A2 * (k * k * d))
        - 9 * (A0 * (k * k * k)) - 6 * (A1 * (k * k * k)) - 3 * (A2 * (k * k * k)) := by
      have hc : 3 * (3 * A0 + 2 * A1 + A2) = 9 * A0 + 6 * A1 + 3 * A2 := by
        rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc 3 3 A0, ← Int.mul_assoc 3 2 A1]; rfl
      rw [hc, Int.mul_sub]
      repeat rw [Int.add_mul]
      have s1 : (9 * A0) * (k * k * d) = 9 * (A0 * (k * k * d)) := Int.mul_assoc 9 A0 _
      have s2 : (6 * A1) * (k * k * d) = 6 * (A1 * (k * k * d)) := Int.mul_assoc 6 A1 _
      have s3 : (3 * A2) * (k * k * d) = 3 * (A2 * (k * k * d)) := Int.mul_assoc 3 A2 _
      have s4 : (9 * A0) * (k * k * k) = 9 * (A0 * (k * k * k)) := Int.mul_assoc 9 A0 _
      have s5 : (6 * A1) * (k * k * k) = 6 * (A1 * (k * k * k)) := Int.mul_assoc 6 A1 _
      have s6 : (3 * A2) * (k * k * k) = 3 * (A2 * (k * k * k)) := Int.mul_assoc 3 A2 _
      rw [s1, s2, s3, s4, s5, s6]; omega
    have r4 : (3 * (A0 + A1 + A2 + A3)) * (k * k * k) =
        3 * (A0 * (k * k * k)) + 3 * (A1 * (k * k * k)) + 3 * (A2 * (k * k * k)) + 3 * (A3 * (k * k * k)) := by
      repeat rw [Int.mul_add]
      repeat rw [Int.add_mul]
      rw [Int.mul_assoc 3 A0 _, Int.mul_assoc 3 A1 _, Int.mul_assoc 3 A2 _, Int.mul_assoc 3 A3 _]
    rw [r1, r2, r3, r4]
    repeat rw [Int.mul_add]
    omega
  have hinst := hgen (4 * (s * s * s) + 20 * (s * s) + 16 * s - 8)
                     (-6 * (s * s * s) - 18 * (s * s) - 8 * s + 16)
                     (4 * (s * s * s) + 4 * (s * s) - 8)
                     (-(s * s * s) + s * s)
  have hb2 : 3 * (4 * (s * s * s) + 20 * (s * s) + 16 * s - 8) +
      2 * (-6 * (s * s * s) - 18 * (s * s) - 8 * s + 16) +
      (4 * (s * s * s) + 4 * (s * s) - 8) =
      4 * (s * s * s) + 28 * (s * s) + 32 * s := by omega
  have hb1 : 3 * (4 * (s * s * s) + 20 * (s * s) + 16 * s - 8) +
      (-6 * (s * s * s) - 18 * (s * s) - 8 * s + 16) =
      6 * (s * s * s) + 42 * (s * s) + 40 * s - 8 := by omega
  have hb0 : 3 * (4 * (s * s * s) + 20 * (s * s) + 16 * s - 8) =
      12 * (s * s * s) + 60 * (s * s) + 48 * s - 24 := by omega
  have hb3 : 3 * ((4 * (s * s * s) + 20 * (s * s) + 16 * s - 8) +
      (-6 * (s * s * s) - 18 * (s * s) - 8 * s + 16) +
      (4 * (s * s * s) + 4 * (s * s) - 8) + (-(s * s * s) + s * s)) =
      3 * (s * s * s) + 21 * (s * s) + 24 * s := by omega
  rw [hb2, hb1, hb0, hb3] at hinst
  exact hinst
