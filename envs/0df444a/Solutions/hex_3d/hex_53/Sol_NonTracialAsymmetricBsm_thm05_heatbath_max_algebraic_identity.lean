-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm05_heatbath_max_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:19:19.255306+00:00
-- url     : https://prove2.me/submissions/5943e914-340b-497c-aab8-03603b7c505a

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (m a b : Int) :
    let N := m + 3
    let numP := b + a * (m + 2)
    let denP := b * N
    (N - 2) * (N * numP - denP) *
      (N ^ 3 * numP - N ^ 2 * numP + N * numP + (N - 2) * denP) =
      N ^ 2 *
        (a * (m + 1) * (m + 2) ^ 2 * (((m ^ 2 + 5 * m + 7) * a) + (m + 4) * b)) := by
  dsimp only
  grind
