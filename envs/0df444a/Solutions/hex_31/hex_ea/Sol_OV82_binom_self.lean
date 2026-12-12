-- Prove2me | solution 1 for OV82.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:39:00.666428+00:00
-- url     : https://prove2.me/submissions/2a756b32-9b5b-4123-b605-1e5aeeef72f2

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    have h0 : binom n (n+1) = 0 := by
      have : ∀ n k : Nat, n < k → binom n k = 0 := by
        intro n
        induction n with
        | zero => intro k h; obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp [binom]
        | succ n ih2 =>
          intro k h; obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp only [binom]; rw [ih2 k (by omega), ih2 (k+1) (by omega)]
      exact this n (n+1) (by omega)
    simp only [binom]; rw [ih, h0]
