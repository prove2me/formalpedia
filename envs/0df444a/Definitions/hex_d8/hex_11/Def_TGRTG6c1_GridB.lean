-- Prove2me | Definitions.hex_d8.hex_11.Def_TGRTG6c1_GridB
-- name    : TGRTG6c1_GridB
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T04:53:43.860625+00:00
-- url     : https://prove2.me/theorems/d811bb3f-c359-57b7-8dab-24b45cfba7b7
-- title:
--   Type I port chunk 6c1_GridB
-- statement:
--   Account-local replica of TG6c1_GridB (renamed imports) for the TypeITotal chain.

import Definitions.hex_5c.hex_5f.Def_TG6_Eta2DDExpand_R
import Definitions.hex_46.hex_b6.Def_TG6b_Eta2DDTaylor_R
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem chk_split_m {n : ℕ} {s m0 m1 w0 w1 : ℚ}
    (hcond : LwQ w1 * (w1 - w0) / 2 ≤ LzQ w1 * (m1 - m0))
    (hl : chk n s m0 ((m0 + m1) / 2) w0 w1 = true)
    (hr : chk n s ((m0 + m1) / 2) m1 w0 w1 = true) :
    chk (n + 1) s m0 m1 w0 w1 = true := by
  simp only [chk, hcond, hl, hr]
  simp

theorem chk_split_w {n : ℕ} {s m0 m1 w0 w1 : ℚ}
    (hcond : ¬ (LwQ w1 * (w1 - w0) / 2 ≤ LzQ w1 * (m1 - m0)))
    (hl : chk n s m0 m1 w0 ((w0 + w1) / 2) = true)
    (hr : chk n s m0 m1 ((w0 + w1) / 2) w1 = true) :
    chk (n + 1) s m0 m1 w0 w1 = true := by
  simp only [chk, hcond, hl, hr]
  simp

theorem gridB_pos : chk 12 1 (-1) 1 0 (2 / 25) = true := by decide +kernel

theorem gridC : chkC 10 0 Xc = true := by decide +kernel

end TernaryGoldbach.MinorArcs


