-- Prove2me | solution 2 for FiniteFreeAnticommutator.d3_endpoint_Y0_factor_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:41:33.681034+00:00
-- url     : https://prove2.me/submissions/191b18e4-abd6-4b6f-bd5f-6c5f73e261a7

import Theorems.hex_8f.hex_04.Thm_FiniteFreeAnticommutator_mul_nonneg_of_nonneg

open FiniteFreeAnticommutator

theorem solution (ta u : Int) (hta : 1 ≤ ta) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    ta * (3 - u * u) - 2 * u = (ta - 1) * (3 - u * u) + (1 - u) * (3 + u) ∧
    0 ≤ ta * (3 - u * u) - 2 * u := by
  have heq : ta * (3 - u * u) - 2 * u = (ta - 1) * (3 - u * u) + (1 - u) * (3 + u) := by
    grind
  constructor
  · exact heq
  · rw [heq]
    have h1 : 0 ≤ ta - 1 := by omega
    have hu_sq : u * u ≤ 1 := by
      have : 0 ≤ (1 - u) * (1 + u) := mul_nonneg_of_nonneg (by omega) (by omega)
      have hexp : (1 - u) * (1 + u) = 1 - u * u := by grind
      omega
    have h2 : 0 ≤ 3 - u * u := by omega
    have h3 : 0 ≤ (ta - 1) * (3 - u * u) := mul_nonneg_of_nonneg h1 h2
    have h4 : 0 ≤ (1 - u) * (3 + u) := mul_nonneg_of_nonneg (by omega) (by omega)
    omega
