-- Prove2me | solution 1 for ShiftedSemigroupCore.wilf_m2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:05:49.379549+00:00
-- url     : https://prove2.me/submissions/d07c53aa-60b8-4283-b293-3144799d58bc

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
open ShiftedSemigroupCore
theorem solution (d : Nat) (hd : 3 ≤ d) :
    3 * d ^ 4 ≤ 4 * (3 * (d - 1) * d ^ 2 + (d - 1) ^ 4) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d-3, by omega⟩
  have : e + 3 - 1 = e + 2 := by omega
  rw [this]
  nlinarith [Nat.zero_le e, Nat.zero_le (e^2), Nat.zero_le (e^3), Nat.zero_le (e^4)]
