-- Prove2me | solution 1 for TransitiveTournamentPGST.euler_odd_shift_term_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:22:00.82243+00:00
-- url     : https://prove2.me/submissions/761ff581-8169-45e2-aed4-a0f1b8e74d56

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (k n d : Nat) :
    (2 * n) ∣ (2 * k * d * n) := by
  refine ⟨k * d, ?_⟩
  have h1 : 2 * n * (k * d) = 2 * k * d * n := by
    calc 2 * n * (k * d) = 2 * (n * (k * d)) := Nat.mul_assoc _ _ _
    _ = 2 * ((k * d) * n) := by rw [Nat.mul_comm n (k * d)]
    _ = 2 * (k * d) * n := (Nat.mul_assoc _ _ _).symm
    _ = 2 * k * d * n := by rw [Nat.mul_assoc 2 k d]
  exact h1.symm
