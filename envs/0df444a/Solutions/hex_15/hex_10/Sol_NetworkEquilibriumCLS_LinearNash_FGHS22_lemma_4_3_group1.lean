-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:12.126141+00:00
-- url     : https://prove2.me/submissions/f72bb609-1695-4137-b86f-2166663fc170

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem FGAux.sbound (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ y ^ 2 * (3 - 2 * y) ∧ y ^ 2 * (3 - 2 * y) ≤ 1 := by
  constructor
  · have : 0 ≤ 3 - 2 * y := by linarith
    positivity
  · nlinarith [mul_nonneg (sq_nonneg (1 - y)) (by linarith : (0:ℝ) ≤ 1 + 2 * y)]

theorem FGAux.lt_abs_of_le_neg {t : ℝ} {e : ℝ} (h : t ≤ e) (he : e < -(1/100)) : 1 / 100 < |t| := by
  rw [abs_of_neg (by linarith)]; linarith

theorem solution (a b c d : ℝ) (h1 : b + 1 ≤ a) (h2 : d + 1 ≤ c) :
    (Sq.mk (mkCorner c .right) (mkCorner a .right) (mkCorner d .right) (mkCorner b .right)).Good := by
  intro x y hx0 hx1 hy0 hy1
  left
  obtain ⟨hs0, hs1⟩ := FGAux.sbound y hy0 hy1
  have key : (Sq.mk (mkCorner c .right) (mkCorner a .right) (mkCorner d .right)
      (mkCorner b .right)).fx x y = -1/2 - 3 * (x * (1 - x)) *
      (1 + 2 * (1 - y ^ 2 * (3 - 2 * y)) * (c - d - 1) + 2 * (y ^ 2 * (3 - 2 * y)) * (a - b - 1)) := by
    simp only [Sq.fx, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  have hbr : 0 ≤ 1 + 2 * (1 - y ^ 2 * (3 - 2 * y)) * (c - d - 1) +
      2 * (y ^ 2 * (3 - 2 * y)) * (a - b - 1) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - y ^ 2 * (3 - 2 * y)) (by linarith : (0:ℝ) ≤ c - d - 1),
      mul_nonneg hs0 (by linarith : (0:ℝ) ≤ a - b - 1)]
  rw [key]
  exact FGAux.lt_abs_of_le_neg (e := -1/2) (by nlinarith [mul_nonneg hxx hbr]) (by norm_num)
