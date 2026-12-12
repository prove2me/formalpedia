-- Prove2me | solution 1 for Helfgott.sum_log_sq_primes_le_book2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T09:08:39.250607+00:00
-- url     : https://prove2.me/submissions/2f971274-d5ec-4cf6-a0a9-886ba7a84689
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3f.hex_6d.Def_V2T65k_LogsqAbel
import Theorems.hex_8d.hex_67.Thm_Helfgott_logsq_large_book

theorem solution (y : ℝ) (hy : 2e6 ≤ y) :
    ∑ p ∈ (Finset.Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤
      1 / 2 * y * Real.log y := by
  rcases lt_or_ge y 50000000 with h | h
  · have hy0 : (0 : ℝ) ≤ y := by linarith
    refine TernaryGoldbach.Prelim.logsq_real (by linarith) (by norm_num) ?_
    have hN : 2000000 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hNlt : ⌊y⌋₊ < 50000000 := (Nat.floor_lt hy0).mpr h
    exact TernaryGoldbach.Prelim.logsq_sieve hN hNlt
  · exact Helfgott.logsq_large_book y h
