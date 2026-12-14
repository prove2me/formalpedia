-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_real_grid_sign_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.772822+00:00
-- url     : https://prove2.me/submissions/83e36c5b-443f-4983-99a1-4acbf503716c

import Mathlib
import Definitions.hex_66.hex_70.Def_TaoFivePrimes_RHBatch01RealGrid
import Definitions.hex_06.hex_5a.Def_TaoFivePrimes_RHBatch01HeightBracketInterface
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
 (RHBatch01HeightBracketInterface.leaves RHBatch01HeightBracketData.certificate).all
  (fun p=>decide (p.l<4096 ∧ p.r<4096 ∧ 2^80≤10^8*(RHBatch01RealGrid.value p.l).natAbs ∧ 2^80≤10^8*(RHBatch01RealGrid.value p.r).natAbs ∧ RHBatch01RealGrid.value p.l*RHBatch01RealGrid.value p.r<0))=true := by
  first | rfl | decide
