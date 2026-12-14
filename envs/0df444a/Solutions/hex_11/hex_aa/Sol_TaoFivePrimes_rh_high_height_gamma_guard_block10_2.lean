-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.07974+00:00
-- url     : https://prove2.me/submissions/3d6b3a9e-855e-44e7-aefe-403e4ae97c04

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_6e.hex_09.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block09
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 10240 ≤ i → i < 11264 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
