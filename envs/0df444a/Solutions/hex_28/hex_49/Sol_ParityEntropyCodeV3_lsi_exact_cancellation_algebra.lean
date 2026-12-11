-- Prove2me | solution 1 for ParityEntropyCodeV3.lsi_exact_cancellation_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:10:00.812588+00:00
-- url     : https://prove2.me/submissions/27e16b36-4175-45c8-9ccf-1277e501261e

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (q p g1 g2 : Int) (hp : 0 ≤ p) (hpq : p < q) :
    ((q + p) * (q - p) * (g1 - g2) * (g1 - g2) = (q * q - p * p) * ((g1 - g2) * (g1 - g2))) ∧
    ((q + p) * (q - p) = q * q - p * p) ∧
    (0 < q - p) ∧
    (q * (q - p) ≤ (q + p) * (q - p)) := by
  refine ⟨by ring, by ring, by omega, ?_⟩
  nlinarith
