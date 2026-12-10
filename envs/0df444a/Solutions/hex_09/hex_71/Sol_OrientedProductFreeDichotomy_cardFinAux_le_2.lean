-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFinAux_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:46:34.793332+00:00
-- url     : https://prove2.me/submissions/3503188a-061c-4b55-8712-61abd1cc9872

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n), cardFinAux P k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    have ih := solution P k (Nat.le_of_succ_le hk)
    dsimp [cardFinAux]
    cases P ⟨k, hk⟩
    · exact Nat.le_trans ih (Nat.le_succ k)
    · exact Nat.succ_le_succ ih
