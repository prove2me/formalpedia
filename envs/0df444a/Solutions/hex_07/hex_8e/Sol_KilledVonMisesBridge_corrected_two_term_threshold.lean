-- Prove2me | solution 1 for KilledVonMisesBridge.corrected_two_term_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:09:22.416881+00:00
-- url     : https://prove2.me/submissions/c2d4ca4f-3bda-44a6-b8ee-67dce3662a32

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (u : Rat) (hlo : (1 : Rat) / 2 ≤ u) :
    (4 * u + 1) * (4 * u + 1) ≤ (9 : Rat) / 8 * (64 * u * u * u) := by
  have hfact : (9 : Rat) / 8 * (64 * u * u * u) - (4 * u + 1) * (4 * u + 1) =
      (2 * u - 1) * (36 * u * u + 10 * u + 1) := by grind
  have h1 : 0 ≤ 2 * u - 1 := by grind
  have h2 : 0 ≤ 36 * u * u + 10 * u + 1 := by
    have hu0 : 0 ≤ u := by grind
    have hu2 : 0 ≤ u * u := Rat.mul_nonneg hu0 hu0
    grind
  have hp : 0 ≤ (2 * u - 1) * (36 * u * u + 10 * u + 1) := Rat.mul_nonneg h1 h2
  grind
