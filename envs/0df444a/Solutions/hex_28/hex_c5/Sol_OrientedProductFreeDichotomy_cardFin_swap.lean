-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:04:57.800826+00:00
-- url     : https://prove2.me/submissions/d62f8988-dd4d-4c51-89ec-dfd4a81957b3

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_8a.hex_5c.Thm_OrientedProductFreeDichotomy_cardFin_congr
import Theorems.hex_99.hex_d1.Thm_OrientedProductFreeDichotomy_cardFin_update
import Theorems.hex_3b.hex_23.Thm_OrientedProductFreeDichotomy_ite_eq_left_of
import Theorems.hex_3e.hex_a6.Thm_OrientedProductFreeDichotomy_ite_eq_right_of

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) (a b : Fin n) :
    cardFin (fun x => P (swapFin a b x)) = cardFin P := by
  by_cases hab : a = b
  · subst hab
    apply cardFin_congr
    intro x
    dsimp [swapFin]
    by_cases hxa : x = a
    · subst hxa; rw [ite_eq_left_of rfl]
    · rw [ite_eq_right_of hxa, ite_eq_right_of hxa]
  · have hpoint : ∀ x : Fin n,
        P (swapFin a b x) = updateFin (updateFin P a (P b)) b (P a) x := by
      intro x
      dsimp [swapFin, updateFin]
      by_cases hxa : x = a
      · subst hxa
        rw [ite_eq_left_of rfl, ite_eq_right_of hab, ite_eq_left_of rfl]
      · rw [ite_eq_right_of hxa]
        by_cases hxb : x = b
        · subst hxb; rw [ite_eq_left_of rfl, ite_eq_left_of rfl]
        · rw [ite_eq_right_of hxb, ite_eq_right_of hxb, ite_eq_right_of hxa]
    rw [cardFin_congr _ _ hpoint]
    have h1 := cardFin_update (updateFin P a (P b)) b (P a)
    have h2 := cardFin_update P a (P b)
    have hba : b ≠ a := fun h => hab h.symm
    have hPb : updateFin P a (P b) b = P b := by
      dsimp [updateFin]; rw [ite_eq_right_of hba]
    rw [hPb] at h1
    have h3 : cardFin (updateFin (updateFin P a (P b)) b (P a)) + boolToNat (P b) =
        cardFin P + boolToNat (P b) := Eq.trans h1 h2
    exact Nat.add_right_cancel h3
