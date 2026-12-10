-- Prove2me | solution 1 for Helfgott.totient_ratio_Fr_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T01:27:26.0965+00:00
-- url     : https://prove2.me/submissions/1e40760d-bae9-4c40-936e-76bdd9542d6e

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
open Real

theorem solution (q : ℕ) (r : ℝ) (hq : 1 ≤ q) (hr : 670 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q ≤ Helfgott.FrbookGamma r := by
  unfold Helfgott.FrbookGamma
  exact le_of_lt (Helfgott.div_totient_lt_book hq (by linarith : 3 ≤ r) hqr)
