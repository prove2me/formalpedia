-- Prove2me | solution 2 for BrauerEPRMatching.k3_fractional_vs_integral_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:02:55.602615+00:00
-- url     : https://prove2.me/submissions/65d62f75-dec4-4400-bf49-5d819d4a632b

theorem solution (d : Int) (hd : 2 ≤ d) :
    2 * d + 4 < 3 * d + 3 := by
  omega
