-- Prove2me | solution 1 for ParityEntropyCodeV3.cert_extended_hamming844_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:08:57.522916+00:00
-- url     : https://prove2.me/submissions/9564baae-0249-45c0-8034-351818425d30

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution :
    ((List.range 256).filter isExtHamming844).length = 16 ∧
    (((List.range 256).filter (fun x => isExtHamming844 x && x != 0)).all
      (fun x => 4 ≤ popcount 8 x)) = true ∧
    (8 * (2 - 1) = 8 ∧ 2 * (2 - 1) + 1 * 16 = 18) := by
  decide +kernel
