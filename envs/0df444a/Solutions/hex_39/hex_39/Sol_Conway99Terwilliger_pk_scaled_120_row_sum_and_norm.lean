-- Prove2me | solution 1 for Conway99Terwilliger.pk_scaled_120_row_sum_and_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:19:51.114366+00:00
-- url     : https://prove2.me/submissions/e5865846-be5f-43ab-a34e-f6249aa627e3

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (100 : Int) - 10 * 2 + 0 * 1 - 9 * 20 + 1 * 20 + 2 * 40 = 0 ∧
    84 * ((100 : Int)^2 + 2 * (-10)^2 + 1 * 0^2 + 20 * (-9)^2 + 20 * 1^2 + 40 * 2^2) = 70 * 120^2 ∧
    84 * (100 : Nat) = 70 * 120 := by decide
