-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.lemma21_sharp_counterexample_certs_p_gt_3_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:24:11.329646+00:00
-- url     : https://prove2.me/submissions/b361deb3-e6a6-4abd-b8d2-d055769617ad

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution :
    (12817 ^ 5 * 5147 ^ 3 ≤ 2452 ^ 3 * 20000 ^ 5 ∧
     49 ^ 8 * 5000 ^ 5 ≤ 1597 ^ 5 * 100 ^ 8 ∧
     1 ^ 8 * 20000 ^ 5 ≤ 39 ^ 5 * 50 ^ 8 ∧
     2 * (1597 * 4) + 39 < 12817) ∧
    (1753 ^ 4 * 53665 ^ 3 ≤ 13268 ^ 3 * 5000 ^ 4 ∧
     199 ^ 7 * 50000 ^ 4 ≤ 4381 ^ 4 * 800 ^ 7 ∧
     1 ^ 7 * 10000 ^ 4 ≤ 1 ^ 4 * 200 ^ 7 ∧
     4 * 4381 + 5 < 1753 * 10) := by
  decide
