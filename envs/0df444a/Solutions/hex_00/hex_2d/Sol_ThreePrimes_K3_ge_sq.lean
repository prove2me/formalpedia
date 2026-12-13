-- Prove2me | solution 1 for ThreePrimes.K3_ge_sq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:24:09.347573+00:00
-- url     : https://prove2.me/submissions/4052de75-526e-45de-b122-f8147d511703

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Theorems.hex_67.hex_3a.Thm_ThreePrimes_K3_ge

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution (N : ℕ) (hN : 8 ≤ N) : (N : ℝ) ^ 2 / 16 ≤ K3 N := by
  refine le_trans ?_ (K3_ge N)
  have h : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
    have h3 : N ≤ 3 * (N / 3) + 2 := by omega
    have h3' : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h0 : 0 ≤ (N : ℝ) / 4 := by positivity
  calc (N : ℝ) ^ 2 / 16 = ((N : ℝ) / 4) ^ 2 := by ring
    _ ≤ ((N / 3 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2
