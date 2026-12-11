-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm25_mlsi_equality_characterization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:41:48.642939+00:00
-- url     : https://prove2.me/submissions/6bd8eb25-1d56-4652-bd6e-279951d9ba25

import Theorems.hex_b8.hex_67.Thm_FrechetJordanPetzMlsi_int_sq_nonneg

open FrechetJordanPetzMlsi

theorem solution (p q : Int) :
    (p - q) * (p - q) >= 0 /\ ((p - q) * (p - q) = 0 <-> p = q) := by
  refine ⟨int_sq_nonneg (p - q), ?_⟩
  constructor
  · intro h
    by_cases he : p = q
    · exact he
    · by_cases hlt : p > q
      · have hp := Int.mul_pos (show p - q > 0 by omega) (show p - q > 0 by omega)
        omega
      · have hn := Int.mul_pos (show q - p > 0 by omega) (show q - p > 0 by omega)
        have heq : (q - p) * (q - p) = (p - q) * (p - q) := by grind
        omega
  · intro h; subst h; grind
