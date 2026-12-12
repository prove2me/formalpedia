-- Prove2me | solution 1 for ExtremalPolynomialGeometry.cheb_step1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:41:26.057568+00:00
-- url     : https://prove2.me/submissions/371e374b-185c-4fed-bf00-f7c04d9cf522

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_98.hex_40.Thm_ExtremalPolynomialGeometry_chebU0_rec

open ExtremalPolynomialGeometry

theorem solution (x : Int) :
    ∀ a : Nat,
      chebT (a + 1) x = x * chebT a x - (1 - x ^ 2) * chebU0 a x ∧
      chebU0 (a + 1) x = chebT a x + x * chebU0 a x
  | 0 => by simp [chebT, chebU0, chebU]
  | 1 => by simp [chebT, chebU0, chebU]; grind
  | a + 2 => by
    have ih1 := solution x (a + 1)
    have ih0 := solution x a
    have hT : chebT (a + 3) x = 2 * x * chebT (a + 2) x - chebT (a + 1) x := rfl
    have hU : chebU0 (a + 3) x = 2 * x * chebU0 (a + 2) x - chebU0 (a + 1) x := chebU0_rec x (a + 1)
    have hT2 : chebT (a + 2) x = 2 * x * chebT (a + 1) x - chebT a x := rfl
    have hU2 : chebU0 (a + 2) x = 2 * x * chebU0 (a + 1) x - chebU0 a x := chebU0_rec x a
    constructor
    · rw [hT, ih1.1, ih0.1, hU2]; grind
    · rw [hU, ih1.2, ih0.2, hT2]; grind
