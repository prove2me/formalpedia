-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.five_ninths_params
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:54:49.980027+00:00
-- url     : https://prove2.me/submissions/75a16f1c-8d0b-4252-b5f9-d00fdaac1a9b

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

theorem solution (p q : ℤ) (hq : 0 < q) (h1 : (1 : ℚ) / 3 < p / q)
    (h2 : (p : ℚ) / q ≤ 5 / 9) :
    3 ∣ 27 * p - 3 * q ∧ 3 ∣ 15 * q - 27 * p ∧ 0 ≤ 15 * q - 27 * p ∧
      15 * q - 27 * p < 27 * p - 3 * q ∧
      ((5 * (27 * p - 3 * q) + (15 * q - 27 * p) : ℤ) : ℚ) /
        ((9 * (27 * p - 3 * q) + 9 * (15 * q - 27 * p) : ℤ) : ℚ) = p / q := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have e1 : (q : ℚ) < 3 * p := by
    rw [lt_div_iff₀ hq'] at h1; linarith
  have e2 : (9 : ℚ) * p ≤ 5 * q := by
    rw [div_le_iff₀ hq'] at h2; linarith
  have i1 : q < 3 * p := by exact_mod_cast e1
  have i2 : 9 * p ≤ 5 * q := by exact_mod_cast e2
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  push_cast
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hq'
  have hd : (9 * (27 * (p : ℚ) - 3 * q) + 9 * (15 * q - 27 * p)) = 108 * q := by ring
  have hn : (5 * (27 * (p : ℚ) - 3 * q) + (15 * q - 27 * p)) = 108 * p := by ring
  rw [hd, hn, div_eq_div_iff (by positivity) hq0]
  ring
