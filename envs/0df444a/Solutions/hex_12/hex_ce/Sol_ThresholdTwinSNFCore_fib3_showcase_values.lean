-- Prove2me | solution 1 for ThresholdTwinSNFCore.fib3_showcase_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:41:55.690039+00:00
-- url     : https://prove2.me/submissions/e9fa7d03-673a-4f56-a87f-8519a664403a

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution :
    fib3 0 = 1 ∧ fib3 1 = 5 ∧ fib3 2 = 21 ∧ fib3 4 = 377 := by
  decide
