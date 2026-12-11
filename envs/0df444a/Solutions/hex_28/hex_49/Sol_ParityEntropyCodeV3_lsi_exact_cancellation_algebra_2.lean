-- Prove2me | solution 2 for ParityEntropyCodeV3.lsi_exact_cancellation_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:40:32.187575+00:00
-- url     : https://prove2.me/submissions/15004bef-1e7f-4ad3-bd5d-ea86bce52048

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (q p g1 g2 : Int) (hp : 0 ≤ p) (hpq : p < q) :
    ((q + p) * (q - p) * (g1 - g2) * (g1 - g2) = (q * q - p * p) * ((g1 - g2) * (g1 - g2))) ∧
    ((q + p) * (q - p) = q * q - p * p) ∧
    (0 < q - p) ∧
    (q * (q - p) ≤ (q + p) * (q - p)) := by
  refine ⟨by grind, by grind, by omega, ?_⟩
  have : 0 ≤ p * (q - p) := Int.mul_nonneg hp (by omega)
  grind
