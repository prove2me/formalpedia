-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_singleton
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-10T13:24:03.861502+00:00
-- url     : https://prove2.me/submissions/4b4d1ef7-9c03-4dcd-81d8-534b56cf10b9

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (a : Fin n) :
    cardFin (fun x : Fin n => decide (x = a)) = 1 := by
  have prefixCount (k : Nat) (hk : k ≤ n) :
      cardFinAux (fun x : Fin n => decide (x = a)) k hk =
        if a.val < k then 1 else 0 := by
    induction k with
    | zero => simp [cardFinAux]
    | succ k ih =>
      rw [cardFinAux, ih]
      by_cases h : k = a.val
      · have he : (⟨k, hk⟩ : Fin n) = a := Fin.ext h
        have hl : ¬ a.val < k := by omega
        have hl' : a.val < k + 1 := by omega
        simp [he, hl, hl', boolToNat]
      · have he : (⟨k, hk⟩ : Fin n) ≠ a := fun e => h (congrArg Fin.val e)
        have hl : a.val < k + 1 ↔ a.val < k := by omega
        simp [he, hl, boolToNat]
  simpa [cardFin, a.isLt] using prefixCount n (Nat.le_refl n)
