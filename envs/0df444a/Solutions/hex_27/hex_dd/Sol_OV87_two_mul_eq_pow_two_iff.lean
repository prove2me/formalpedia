-- Prove2me | solution 1 for OV87.two_mul_eq_pow_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:33:02.711722+00:00
-- url     : https://prove2.me/submissions/d37de57d-dd8c-4293-8063-dd544a0d6fa5

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution (t : Nat) : 2 * t = 2 ^ t ↔ t = 1 ∨ t = 2 := by
  constructor
  · intro h
    match t with
    | 0 => simp at h
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | k + 3 =>
      have hge : 2 * (k + 3) < 2 ^ (k + 3) := by
        clear h
        induction k with
        | zero => decide
        | succ m ihm =>
          have hpow : 2 ^ (m + 1 + 3) = 2 ^ (m + 3) + 2 ^ (m + 3) := by
            rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.pow_succ, Nat.mul_two]
          omega
      omega
  · intro h
    rcases h with rfl | rfl <;> decide
