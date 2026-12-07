-- Prove2me | solution 1 for Helfgott.ghatYbook_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T14:45:20.107568+00:00
-- url     : https://prove2.me/submissions/f127d533-e87b-4896-885c-4648d4dfb51c

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics

open Helfgott

theorem solution {y n : ℝ} (hy : 1 ≤ y) (hn : 0 < n) : 0 ≤ ghatYbook y n := by
  have hfun : 0 ≤ hfunbook y := by
    unfold hfunbook
    have hy0 : (0:ℝ) ≤ y := by linarith
    have h1 : (0:ℝ) ≤ y ^ (-1 / 6 : ℝ) := Real.rpow_nonneg hy0 _
    have h2 : (0:ℝ) ≤ Real.log y := Real.log_nonneg hy
    have h3 : (0:ℝ) ≤ Real.log y ^ (3 / 2 : ℝ) := Real.rpow_nonneg h2 _
    have h4 : (0:ℝ) ≤ y ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hy0 _
    have h5 : (0:ℝ) ≤ 0.276 * y ^ (-1 / 6 : ℝ) * Real.log y ^ (3 / 2 : ℝ) := by positivity
    have h6 : (0:ℝ) ≤ 1234 * y ^ (-1 / 3 : ℝ) * Real.log y := by positivity
    linarith
  unfold ghatYbook
  have hm : 0 ≤ max (gxbook y n) (hfunbook y) := le_trans hfun (le_max_right _ _)
  have h1 : (0:ℝ) ≤ 1.398 * max (gxbook y n) (hfunbook y) := mul_nonneg (by norm_num) hm
  have hq : (0:ℝ) ≤ 670 / n := div_nonneg (by norm_num) hn.le
  have h2 : (0:ℝ) ≤ 17 * (670 / n) ^ 3 / 3 := by positivity
  linarith

