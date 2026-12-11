-- Prove2me | solution 2 for OrientedProductFreeDichotomy.cardFin_singleton
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:07:05.570269+00:00
-- url     : https://prove2.me/submissions/9a9cba8d-873b-414c-be61-9484d8a92468

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_8a.hex_5c.Thm_OrientedProductFreeDichotomy_cardFin_congr
import Theorems.hex_99.hex_d1.Thm_OrientedProductFreeDichotomy_cardFin_update
import Theorems.hex_30.hex_aa.Thm_OrientedProductFreeDichotomy_cardFin_zero_of_false
import Theorems.hex_3b.hex_23.Thm_OrientedProductFreeDichotomy_ite_eq_left_of
import Theorems.hex_3e.hex_a6.Thm_OrientedProductFreeDichotomy_ite_eq_right_of

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (a : Fin n) :
    cardFin (fun x : Fin n => decide (x = a)) = 1 := by
  have h0 : cardFin (fun _ : Fin n => false) = 0 :=
    cardFin_zero_of_false _ (fun _ => rfl)
  have hupd := cardFin_update (fun _ : Fin n => false) a true
  rw [h0] at hupd
  have hcongr : ∀ x : Fin n, decide (x = a) = updateFin (fun _ : Fin n => false) a true x := by
    intro x
    dsimp [updateFin]
    by_cases hxa : x = a
    · rw [ite_eq_left_of hxa, decide_eq_true hxa]
    · rw [ite_eq_right_of hxa, decide_eq_false hxa]
  rw [cardFin_congr _ _ hcongr]
  dsimp [boolToNat] at hupd
  exact hupd
