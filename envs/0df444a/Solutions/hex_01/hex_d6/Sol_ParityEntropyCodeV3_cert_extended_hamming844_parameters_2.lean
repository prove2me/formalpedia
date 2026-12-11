-- Prove2me | solution 2 for ParityEntropyCodeV3.cert_extended_hamming844_parameters
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:43:09.031839+00:00
-- url     : https://prove2.me/submissions/2d5843c3-2e36-436b-9188-4e4267249c8c

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution :
    ((List.range 256).filter isExtHamming844).length = 16 ∧
    (((List.range 256).filter (fun x => isExtHamming844 x && x != 0)).all
      (fun x => 4 ≤ popcount 8 x)) = true ∧
    (8 * (2 - 1) = 8 ∧ 2 * (2 - 1) + 1 * 16 = 18) := by
  decide
