-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_zero_of_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:02:54.9282+00:00
-- url     : https://prove2.me/submissions/1b3d58d0-5a64-4e6e-b291-283926819176

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_4a.hex_80.Thm_OrientedProductFreeDichotomy_cardFinAux_zero_of_false

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool)
    (h : ∀ x : Fin n, P x = false) : cardFin P = 0 :=
  cardFinAux_zero_of_false P h n (Nat.le_refl n)
