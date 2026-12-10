-- Prove2me | solution 2 for TransitiveTournamentPGST.euler_odd_shift_term_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:22:19.705414+00:00
-- url     : https://prove2.me/submissions/cd47f319-ca8a-41bc-bfda-630869b5799b

import Mathlib.Tactic

theorem solution (k n d : Nat) :
    (2 * n) ∣ (2 * k * d * n) := ⟨k * d, by ring⟩
