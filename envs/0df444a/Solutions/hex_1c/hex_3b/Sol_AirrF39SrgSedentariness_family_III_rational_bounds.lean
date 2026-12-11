-- Prove2me | solution 1 for AirrF39SrgSedentariness.family_III_rational_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:33:05.822851+00:00
-- url     : https://prove2.me/submissions/b6f41561-be5d-48d1-969d-66be36904603

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (r : Nat) (hr : r ≥ 1) :
    4 * (r + 1) ≤ 3 * r * (2 * r + 1) ∧ 15 * 22 * 22 * 10 < 16 * 7 * 7 * 100 := by
  constructor
  · have h := Nat.mul_le_mul_right r hr
    have h2 : 3 * r * (2 * r + 1) = 6 * (r * r) + 3 * r := by
      have : 3 * r * (2 * r) = 6 * (r * r) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [Nat.mul_add, Nat.mul_one, this]
    omega
  · decide
