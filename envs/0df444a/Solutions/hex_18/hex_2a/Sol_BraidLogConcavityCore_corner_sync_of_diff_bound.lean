-- Prove2me | solution 1 for BraidLogConcavityCore.corner_sync_of_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:05:11.527295+00:00
-- url     : https://prove2.me/submissions/b1fa0f6d-509f-432c-8ab3-04f77fd7d7ed

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN
import Theorems.hex_c0.hex_80.Thm_BraidLogConcavityCore_ramp_sync_of_diff_bound

open BraidLogConcavityCore

theorem solution (P ap bm b bp : Int)
    (hap : ap ≤ P) (hbm : 0 ≤ bm)
    (hdiff : (P - 1) * (bp - b) ≤ (P + 1) * (b - bm)) :
    (P - 1) * bp + ap * bm ≤ 2 * P * b := by
  have hramp := ramp_sync_of_diff_bound (P - 1) bm b bp (by
    have heq : (P - 1) + 2 = P + 1 := by omega
    rw [heq]; exact hdiff)
  have h1 : (P - 1) + 2 = P + 1 := by omega
  have h2 : (P - 1) + 1 = P := by omega
  rw [h1, h2] at hramp
  have hslack : ap * bm ≤ (P + 1) * bm := Int.mul_le_mul_of_nonneg_right (by omega) hbm
  omega
