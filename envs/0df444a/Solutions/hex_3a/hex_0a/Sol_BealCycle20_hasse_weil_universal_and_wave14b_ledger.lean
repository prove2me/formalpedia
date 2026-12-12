-- Prove2me | solution 1 for BealCycle20.hasse_weil_universal_and_wave14b_ledger
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:10:41.193641+00:00
-- url     : https://prove2.me/submissions/a973cf3f-507f-4d93-a04f-c5e75b386464

import Mathlib
import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution :
    (∀ p : Nat, 163 ≤ p → (p - 7) ^ 2 > 144 * p) ∧
    (∀ p : Nat, 709 ≤ p → (p - 14) ^ 2 > 676 * p) ∧
    9242468212637 + 2049214962430 = 11291683175067 ∧
    250000 ^ 7 < 2 ^ 128 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    have : 163 + q - 7 = 156 + q := by omega
    rw [this]; nlinarith
  · intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    have : 709 + q - 14 = 695 + q := by omega
    rw [this]; nlinarith
