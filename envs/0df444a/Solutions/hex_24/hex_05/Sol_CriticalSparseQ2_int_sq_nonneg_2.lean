-- Prove2me | solution 2 for CriticalSparseQ2.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:31:30.365843+00:00
-- url     : https://prove2.me/submissions/009a137d-2cd6-4a92-9fb2-e7d89e2dcd6d

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hle : a ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle
