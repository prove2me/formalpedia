-- Prove2me | solution 1 for Helfgott.totient_ratio_Fr_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T08:17:23.113716+00:00
-- url     : https://prove2.me/submissions/b8917628-a933-418a-94aa-7f94d5f5280f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Theorems.hex_49.hex_00.Thm_Helfgott_div_totient_Fr_precision_book

open Real
open Helfgott

theorem solution (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Frbook r := by
  simpa [Frbook] using
    (Helfgott.div_totient_Fr_precision_book q r hq hr hqr)
