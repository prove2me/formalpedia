-- Prove2me | solution 1 for QuantumSchrijver.thm_density_comonotonic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:43:42.959547+00:00
-- url     : https://prove2.me/submissions/aace60f3-f405-42d9-b37e-79c741b39e65

import Theorems.hex_b1.hex_59.Thm_QuantumSchrijver_thm_comonotonic_density_factor

open QuantumSchrijver

theorem solution (a b S : Int)
    (hab : b ≤ a) (hsum : a + b ≤ S) :
    b * (S - b) ≤ a * (S - a) := by
  have hfac := thm_comonotonic_density_factor a b S
  have h3 : 0 ≤ (a - b) * (S - a - b) := Int.mul_nonneg (by omega) (by omega)
  omega
