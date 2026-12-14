-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.097959+00:00
-- url     : https://prove2.me/submissions/62b1cf46-5010-425b-90d7-a349a07db222

import Mathlib
import Definitions.hex_3c.hex_57.Def_TaoFivePrimes_RHHighFFTInputR13
import Definitions.hex_c8.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI13
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR13.rows,RHHighFFTInputI13.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
