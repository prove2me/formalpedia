-- Prove2me | solution 2 for BrauerEPRMatching.golden_ratio_d2_upper_r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:02:38.791757+00:00
-- url     : https://prove2.me/submissions/a4d80979-7035-4b02-ad49-2438ac081b02

theorem solution (r_num r_den : Int) (hr : r_den ≤ 2 * r_num) :
    5 * (2 * (r_den + r_num)) ≤ 6 * (r_den + 3 * r_num) := by
  omega
