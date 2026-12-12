-- Prove2me | solution 1 for ForgottenOrderV2.tetrahedral_equality_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:58.402904+00:00
-- url     : https://prove2.me/submissions/7a4cae0b-010a-40da-8b4d-5e94807cf394

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (m1 m2 m3 R : Int)
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (hR : 0 < R) (hsum : m1 + m2 + m3 = 4 * R) :
    (9 * m3 * (m1 + m2) = 32 * R * R) ↔ (3 * m1 = 4 * R ∧ 3 * m2 = 4 * R ∧ 3 * m3 = 4 * R) := by
  have h : m1 + m2 = 4 * R - m3 := by omega
  constructor
  · intro h1
    rw [h] at h1
    have hf : (3 * m3 - 4 * R) * (3 * m3 - 8 * R) = 0 := by nlinarith [h1]
    have hlt : 3 * m3 - 8 * R < 0 := by omega
    have h4 : 3 * m3 = 4 * R := by
      rcases mul_eq_zero.mp hf with h5 | h5
      · omega
      · omega
    omega
  · rintro ⟨a, b, c⟩
    have e2 : 3 * (m1 + m2) = 8 * R := by omega
    have : 9 * m3 * (m1 + m2) = 3 * (3 * m3) * (m1 + m2) := by ring
    rw [this, c]
    nlinarith [e2]
