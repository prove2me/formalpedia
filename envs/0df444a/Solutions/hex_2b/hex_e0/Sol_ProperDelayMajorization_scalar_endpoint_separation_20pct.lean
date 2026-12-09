-- Prove2me | solution 1 for ProperDelayMajorization.scalar_endpoint_separation_20pct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:22:15.427933+00:00
-- url     : https://prove2.me/submissions/e884021a-2a9f-4acf-848a-72892b3cd7d4

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution :
    let twoBeta : List Int := [20, 16, 4]
    let twoBetaTilde : List Int := [20, 10, 10]
    prefixSum 1 twoBeta = prefixSum 1 twoBetaTilde ∧
    prefixSum 3 twoBeta = prefixSum 3 twoBetaTilde ∧
    prefixSum 2 twoBeta = 36 ∧
    prefixSum 2 twoBetaTilde = 30 ∧
    5 * prefixSum 2 twoBeta = 6 * prefixSum 2 twoBetaTilde := by
  simp [prefixSum]
