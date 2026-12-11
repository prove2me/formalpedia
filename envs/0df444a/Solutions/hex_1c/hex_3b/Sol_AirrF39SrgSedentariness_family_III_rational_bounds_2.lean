-- Prove2me | solution 2 for AirrF39SrgSedentariness.family_III_rational_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:34:34.292846+00:00
-- url     : https://prove2.me/submissions/be4b07c9-64b9-4129-97cd-834c02e20ad9

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (r : Nat) (hr : r ≥ 1) :
    4 * (r + 1) ≤ 3 * r * (2 * r + 1) ∧ 15 * 22 * 22 * 10 < 16 * 7 * 7 * 100 := by
  refine ⟨?_, by omega⟩
  have hrr : 1 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have hexp : 3 * r * (2 * r + 1) = 6 * (r * r) + 3 * r := by
    simp only [Nat.mul_add, Nat.mul_one]
    have : 3 * r * (2 * r) = 6 * (r * r) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc r 2 r, Nat.mul_comm r 2, Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  omega
