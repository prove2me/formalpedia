-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.prodExcept_eq_mul_except2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:10:01.974807+00:00
-- url     : https://prove2.me/submissions/6a362311-0644-4b18-8ec6-b1dc2b30125d

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_95.hex_01.Thm_EigenvalueLocalizationRootGeometry_prodExcept_eq_except2_lt

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i j : Nat) (hij : i < j) :
    ∀ n : Nat, 1 ≤ i → j ≤ n → prodExcept x i n = x j * prodExcept2 x i j n
  | 0, _, h => by omega
  | r + 1, hi1, hjr => by
    rw [prodExcept, prodExcept2]
    by_cases hjeq : r + 1 = j
    · subst hjeq
      have hne : r + 1 ≠ i := by omega
      have hrest := prodExcept_eq_except2_lt x i (r + 1) r (by omega)
      simp only [hne, or_true, ↓reduceIte, hrest]; grind
    · have ih := solution x i j hij r hi1 (by omega)
      have hni : r + 1 ≠ i := by omega
      simp only [hni, hjeq, or_self, ↓reduceIte, ih]; grind
