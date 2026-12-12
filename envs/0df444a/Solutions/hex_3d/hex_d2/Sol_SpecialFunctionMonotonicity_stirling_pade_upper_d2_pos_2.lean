-- Prove2me | solution 2 for SpecialFunctionMonotonicity.stirling_pade_upper_d2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:50:17.081333+00:00
-- url     : https://prove2.me/submissions/5f003e67-8753-4f0b-b4d2-e779e5eb35ca

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_7d.hex_79.Thm_SpecialFunctionMonotonicity_pow_nonneg_int

open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 0 ≤ x) :
    0 < 218491 * x ^ 8 + 873964 * x ^ 7 + 1508857 * x ^ 6 + 1467697 * x ^ 5
        + 928795 * x ^ 4 + 431053 * x ^ 3 + 153237 * x ^ 2 + 36666 * x + 8586 := by
  have h1 := pow_nonneg_int x hx 1
  have h2 := pow_nonneg_int x hx 2
  have h3 := pow_nonneg_int x hx 3
  have h4 := pow_nonneg_int x hx 4
  have h5 := pow_nonneg_int x hx 5
  have h6 := pow_nonneg_int x hx 6
  have h7 := pow_nonneg_int x hx 7
  have h8 := pow_nonneg_int x hx 8
  omega
