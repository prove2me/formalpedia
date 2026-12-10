-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFinAux_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:50:30.63385+00:00
-- url     : https://prove2.me/submissions/0db149c9-c9e2-44e7-81fe-d2806b383850

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk ≤ k := by
  intro k
  induction k with
  | zero => intro hk; simp [cardFinAux]
  | succ k ih =>
    intro hk
    have := ih (Nat.le_of_succ_le hk)
    simp only [cardFinAux]
    cases P ⟨k, hk⟩ <;> simp [boolToNat] <;> omega
