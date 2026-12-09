-- Prove2me | solution 1 for QuantumGraphPowerInertia.two_mul_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:33:36.682312+00:00
-- url     : https://prove2.me/submissions/09b3f4a1-1481-43de-bc18-476155933774

import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia

theorem solution (k : Int) : 2 * k ≠ 1 := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => intro h; cases h
    | succ m =>
      intro h
      have : (2 : Int) * Int.ofNat (m + 1) = Int.ofNat (2 * (m + 1)) := rfl
      rw [this] at h
      have hnat : 2 * (m + 1) = 1 := Int.ofNat.inj h
      cases m <;> cases hnat
  | negSucc n =>
    intro h
    have hnat : 2 * (n + 1) = (2 * n + 1) + 1 := by
      rw [Nat.mul_add]
    have : (2 : Int) * Int.negSucc n = Int.negSucc (2 * n + 1) := by
      show Int.negOfNat (2 * (n + 1)) = Int.negSucc (2 * n + 1)
      rw [hnat]
      rfl
    rw [this] at h
    cases h
