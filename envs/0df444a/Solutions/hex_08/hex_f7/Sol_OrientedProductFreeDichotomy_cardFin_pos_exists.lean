-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_pos_exists
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:02:21.231023+00:00
-- url     : https://prove2.me/submissions/1c7d067b-9de3-40b5-9db9-dff270589c20

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_48.hex_af.Thm_OrientedProductFreeDichotomy_cardFinAux_pos_exists

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool)
    (h : 0 < cardFin P) : ∃ x : Fin n, P x = true :=
  cardFinAux_pos_exists P n (Nat.le_refl n) h
