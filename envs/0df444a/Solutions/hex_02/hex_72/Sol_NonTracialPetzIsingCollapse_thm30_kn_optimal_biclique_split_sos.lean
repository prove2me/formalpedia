-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm30_kn_optimal_biclique_split_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:02:35.942635+00:00
-- url     : https://prove2.me/submissions/c6e4d2af-b53f-490c-bdf2-a9dcace78ed2

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (p n : Int) (hp : p ≥ 0) (hpn : p ≤ n) :
    27 * p * (n - p) * (n - p) ≤ 4 * n * n * n := by
  have hident : 4 * n * n * n - 27 * p * (n - p) * (n - p)
      = (n - 3 * p) * (n - 3 * p) * (4 * n - 3 * p) := by
    grind
  have hsq : (n - 3 * p) * (n - 3 * p) ≥ 0 := by
    by_cases h : n - 3 * p ≥ 0
    · exact Int.mul_nonneg h h
    · have h2 : 3 * p - n > 0 := by omega
      have := Int.mul_pos h2 h2
      grind
  have hpos : 4 * n - 3 * p ≥ 0 := by omega
  have hprod : (n - 3 * p) * (n - 3 * p) * (4 * n - 3 * p) ≥ 0 := Int.mul_nonneg hsq hpos
  omega
