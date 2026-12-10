-- Prove2me | solution 1 for BrauerEPRMatching.golden_ratio_d2_exact_sos_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:02.221881+00:00
-- url     : https://prove2.me/submissions/58ec8fc2-490d-4c97-8160-5027a2f46a16

import Mathlib.Tactic

theorem solution (r_num r_den : Int) :
    0 ≤ 1000 * (2 * (r_den * r_den) - 2 * (r_num * r_den) + r_num * r_num)
        - 2 * 809 * (r_den * r_den - r_num * r_num) := by
  nlinarith [sq_nonneg (2618*r_num - 1000*r_den), sq_nonneg r_den]
