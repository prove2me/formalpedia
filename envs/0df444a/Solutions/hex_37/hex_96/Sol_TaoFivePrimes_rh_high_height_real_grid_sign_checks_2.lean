-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_real_grid_sign_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.637154+00:00
-- url     : https://prove2.me/submissions/b0820d61-1bb9-4c27-a969-6a47eb3ecbc0

import Mathlib
import Definitions.hex_85.hex_31.Def_TaoFivePrimes_RHHighRealGrid
import Definitions.hex_a1.hex_a8.Def_TaoFivePrimes_RHHighHeightBracketInterface
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
 (RHHighHeightBracketInterface.leaves RHHighHeightBracketData.certificate).all
  (fun p=>decide (p.l<4096 ∧ p.r<4096 ∧ 2^80≤10^8*(RHHighRealGrid.value p.l).natAbs ∧ 2^80≤10^8*(RHHighRealGrid.value p.r).natAbs ∧ RHHighRealGrid.value p.l*RHHighRealGrid.value p.r<0))=true := by
  first | rfl | decide
