-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:42.427914+00:00
-- url     : https://prove2.me/submissions/57d421bd-3dcc-4ecf-8747-12f9732b7e34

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

theorem solution (a b c d : ℝ) (h1 : b + 1 ≤ a) (h2 : a + 1 ≤ c) (h3 : b + 1 ≤ d)
    (h4 : d - 1 ≤ c) :
    (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up) (mkCorner b .right)).Good := by
  intro x y hx0 hx1 hy0 hy1
  obtain ⟨sy0, sy1⟩ := FGAux.sbound y hy0 hy1
  obtain ⟨sx0, sx1⟩ := FGAux.sbound x hx0 hx1
  rcases le_or_gt y (2/3) with hy | hy
  · right
    have key : (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up)
        (mkCorner b .right)).fy x y = -1/2 * (1 - y) * (1 + 3 * y * (1 + 2 * x + 4 * (c - a - 1/2) *
          (1 - x ^ 2 * (3 - 2 * x)) + 2 * (2 * d - 2 * b - 2) * (x ^ 2 * (3 - 2 * x)))) := by
      simp only [Sq.fy, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
    have hbr : 0 ≤ 1 + 2 * x + 4 * (c - a - 1/2) * (1 - x ^ 2 * (3 - 2 * x)) +
        2 * (2 * d - 2 * b - 2) * (x ^ 2 * (3 - 2 * x)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x ^ 2 * (3 - 2 * x)) (by linarith : (0:ℝ) ≤ c - a - 1/2),
        mul_nonneg sx0 (by linarith : (0:ℝ) ≤ 2 * d - 2 * b - 2)]
    rw [key]
    exact FGAux.lt_abs_of_le_neg (e := -1/6)
      (by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - y) hy0) hbr]) (by norm_num)
  · left
    have key : (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up)
        (mkCorner b .right)).fx x y = -1/2 * (y ^ 2 * (3 - 2 * y)) - 3 * (x * (1 - x)) *
          ((2 * a - 2 * b - 1) * (y ^ 2 * (3 - 2 * y)) + 2 * (c - d) * (1 - y ^ 2 * (3 - 2 * y))) := by
      simp only [Sq.fx, mkCorner, Arrow.gx, Arrow.gy, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring
    have hs23 : 2 / 3 ≤ y ^ 2 * (3 - 2 * y) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y - 2/3) (by linarith : (0:ℝ) ≤ 1 - y),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ y - 2/3) (by linarith : (0:ℝ) ≤ 1 - y)) hy0]
    have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
    have hbr : 0 ≤ (2 * a - 2 * b - 1) * (y ^ 2 * (3 - 2 * y)) + 2 * (c - d) * (1 - y ^ 2 * (3 - 2 * y)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * a - 2 * b - 2) sy0,
        mul_nonneg (by linarith : (0:ℝ) ≤ c - d + 1) (by linarith : (0:ℝ) ≤ 1 - y ^ 2 * (3 - 2 * y))]
    rw [key]
    exact FGAux.lt_abs_of_le_neg (e := -1/3) (by nlinarith [mul_nonneg hxx hbr]) (by norm_num)
