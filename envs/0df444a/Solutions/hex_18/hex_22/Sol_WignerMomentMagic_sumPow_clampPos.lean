-- Prove2me | solution 1 for WignerMomentMagic.sumPow_clampPos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:53:56.35531+00:00
-- url     : https://prove2.me/submissions/96074fab-1984-4385-b847-b9b8a9125417

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (k : Nat) (hk : 1 ≤ k) (xs : List Int) :
    sumPow k (xs.map clampPos) = sumPosPow k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumPow, sumPosPow, clampPos]
    cases Int.decLt x 0 with
    | isTrue hx =>
      simp only [hx, ↓reduceIte]
      have hz : ipowInt 0 k = 0 := by
        cases k with
        | zero => omega
        | succ j => simp [ipowInt]
      rw [hz, ih]
    | isFalse hx =>
      simp only [hx, ↓reduceIte]
      rw [ih]
