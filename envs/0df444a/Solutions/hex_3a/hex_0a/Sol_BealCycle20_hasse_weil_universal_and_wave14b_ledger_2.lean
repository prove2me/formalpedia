-- Prove2me | solution 2 for BealCycle20.hasse_weil_universal_and_wave14b_ledger
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:11:08.921714+00:00
-- url     : https://prove2.me/submissions/23202070-e8c4-464a-b73e-28ad2d03945a

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution :
    (∀ p : Nat, 163 ≤ p → (p - 7) ^ 2 > 144 * p) ∧
    (∀ p : Nat, 709 ≤ p → (p - 14) ^ 2 > 676 * p) ∧
    9242468212637 + 2049214962430 = 11291683175067 ∧
    250000 ^ 7 < 2 ^ 128 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro p hp
    have hk : p - 7 = (p - 163) + 156 := by omega
    rw [hk, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hnn : 0 ≤ (p - 163) * (p - 163) := Nat.zero_le _
    omega
  · intro p hp
    have hk : p - 14 = (p - 709) + 695 := by omega
    rw [hk, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hnn : 0 ≤ (p - 709) * (p - 709) := Nat.zero_le _
    omega
