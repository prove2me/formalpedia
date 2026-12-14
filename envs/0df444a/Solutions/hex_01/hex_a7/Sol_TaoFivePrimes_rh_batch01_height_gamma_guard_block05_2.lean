-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.200623+00:00
-- url     : https://prove2.me/submissions/1103e355-ef88-405a-9c0d-651177cabb92

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 5120 ≤ i → i < 6144 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
