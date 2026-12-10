-- Prove2me | solution 2 for BrauerEPRMatching.golden_ratio_d2_exact_sos_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:02:22.139305+00:00
-- url     : https://prove2.me/submissions/2d026fb6-43b4-4863-8f94-76a59b9ab428

import Theorems.hex_9d.hex_48.Thm_BrauerEPRMatching_expand_sq_diff
import Theorems.hex_ca.hex_36.Thm_BrauerEPRMatching_int_sq_nonneg

open BrauerEPRMatching

theorem solution (r_num r_den : Int) :
    0 ≤ 1000 * (2 * (r_den * r_den) - 2 * (r_num * r_den) + r_num * r_num)
        - 2 * 809 * (r_den * r_den - r_num * r_num) := by
  have hsq := int_sq_nonneg (2618 * r_num - 1000 * r_den)
  have hsq2 := int_sq_nonneg r_den
  rw [expand_sq_diff 2618 1000 r_num r_den] at hsq
  have hpos : 0 ≤ 876 * (r_den * r_den) := Int.mul_nonneg (by decide) hsq2
  omega
