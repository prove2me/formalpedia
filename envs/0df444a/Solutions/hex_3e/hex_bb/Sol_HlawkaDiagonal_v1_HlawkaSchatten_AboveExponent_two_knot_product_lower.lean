-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_product_lower
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T02:23:51.233845+00:00
-- url     : https://prove2.me/submissions/f58225b8-7634-4014-a263-25565bb6e0d7

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem solution {a b x0 x1 y0 y1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (horder : 0 ≤ (x0-x1)*(y0-y1)) :
    (a*x0+b*x1)*(a*y0+b*y1) ≤ a*x0*y0+b*x1*y1 := by
  have he := two_knot_covariance (x0:=x0) (x1:=x1) (y0:=y0) (y1:=y1) hab
  have hh := mul_nonneg (mul_nonneg ha hb) horder
  nlinarith only [he, hh]
