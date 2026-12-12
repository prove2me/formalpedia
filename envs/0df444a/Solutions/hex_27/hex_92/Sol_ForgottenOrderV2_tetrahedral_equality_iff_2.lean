-- Prove2me | solution 2 for ForgottenOrderV2.tetrahedral_equality_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:33:40.954038+00:00
-- url     : https://prove2.me/submissions/4d180908-b7d2-4e3a-8dc7-3d9209ea8261

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (m1 m2 m3 R : Int)
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (hR : 0 < R) (hsum : m1 + m2 + m3 = 4 * R) :
    (9 * m3 * (m1 + m2) = 32 * R * R) ↔ (3 * m1 = 4 * R ∧ 3 * m2 = 4 * R ∧ 3 * m3 = 4 * R) := by
  have hid : 32 * R * R - 9 * m3 * (m1 + m2) = (4 * R - 3 * m3) * (8 * R - 3 * m3) := by
    have : m1 + m2 = 4 * R - m3 := by omega
    rw [this]; grind
  constructor
  · intro heq
    have hzero : (4 * R - 3 * m3) * (8 * R - 3 * m3) = 0 := by omega
    have hpos : 8 * R - 3 * m3 ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hzero with h4 | h8
    · have : 3 * m3 = 4 * R := by omega
      omega
    · exact False.elim (hpos h8)
  · rintro ⟨h1, h2, h3⟩
    have : 4 * R - 3 * m3 = 0 := by omega
    rw [this, Int.zero_mul] at hid
    omega
