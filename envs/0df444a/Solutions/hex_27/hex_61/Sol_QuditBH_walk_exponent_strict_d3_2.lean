-- Prove2me | solution 2 for QuditBH.walk_exponent_strict_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:05:01.375057+00:00
-- url     : https://prove2.me/submissions/adac2763-c872-4991-992a-d3b082a12ef8

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (d : Nat) (hd : 3 <= d) :
    d * d + 4 * d + 3 <= 4 * walkM d * (walkK d + 2) := by
  unfold walkK walkM
  have hne : d ≠ 2 := by omega
  simp only [hne, ↓reduceIte]
  by_cases heven : d % 2 = 0
  · let r := d / 2
    have hdr : d = 2 * r := by omega
    have hr2 : 2 <= r := by omega
    have hm : (d + 2) / 2 = r + 1 := by omega
    have hk : d - (r + 1) = r - 1 := by omega
    rw [hm, hk, hdr]
    have h1 : r - 1 + 2 = r + 1 := by omega
    rw [h1]
    have hlhs : 2 * r * (2 * r) + 4 * (2 * r) = 4 * (r * r) + 8 * r := by
      have h4r : 2 * r * (2 * r) = 4 * (r * r) := by
        rw [Nat.mul_assoc 2 r, Nat.mul_comm r (2 * r), Nat.mul_assoc 2 r r, ← Nat.mul_assoc 2 2 (r * r)]
      rw [h4r]
      omega
    have hrhs : 4 * (r + 1) * (r + 1) = 4 * (r * r) + 8 * r + 4 := by
      rw [Nat.mul_add 4 r 1, Nat.mul_one, Nat.add_mul (4 * r) 4 (r + 1),
          Nat.mul_add (4 * r) r 1, Nat.mul_one, Nat.mul_add 4 r 1, Nat.mul_one,
          Nat.mul_assoc 4 r r]
      omega
    rw [hlhs, hrhs]
    omega
  · let r := d / 2
    have hdr : d = 2 * r + 1 := by omega
    have hm : (d + 2) / 2 = r + 1 := by omega
    have hk : d - (r + 1) = r := by omega
    rw [hm, hk, hdr]
    have hlhs : (2 * r + 1) * (2 * r + 1) + 4 * (2 * r + 1) = 4 * (r * r) + 12 * r + 5 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h4r : 2 * r * (2 * r) = 4 * (r * r) := by
        rw [Nat.mul_assoc 2 r, Nat.mul_comm r (2 * r), Nat.mul_assoc 2 r r, ← Nat.mul_assoc 2 2 (r * r)]
      rw [h4r]
      omega
    have hrhs : 4 * (r + 1) * (r + 2) = 4 * (r * r) + 12 * r + 8 := by
      rw [Nat.mul_add 4 r 1, Nat.mul_one, Nat.add_mul (4 * r) 4 (r + 2),
          Nat.mul_add (4 * r) r 2, Nat.mul_add 4 r 2, Nat.mul_assoc 4 r r]
      have h8 : 4 * r * 2 = 8 * r := by
        rw [Nat.mul_comm (4 * r) 2, ← Nat.mul_assoc 2 4 r]
      rw [h8]
      omega
    rw [hlhs, hrhs]
    omega
