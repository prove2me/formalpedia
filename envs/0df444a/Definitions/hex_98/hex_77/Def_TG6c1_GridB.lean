-- Prove2me | Definitions.hex_98.hex_77.Def_TG6c1_GridB
-- name    : TG6c1_GridB
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T09:21:50.233004+00:00
-- url     : https://prove2.me/theorems/987714d3-7bbd-5a09-b11e-b342895ca3ca
-- title:
--   Type I port chunk 6c1_GridB
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization (Lean 4.35 upstream, ported to 4.33).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_ba.hex_fb.Def_TG6_Eta2DDExpand
import Definitions.hex_71.hex_eb.Def_TG6b_Eta2DDTaylor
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


