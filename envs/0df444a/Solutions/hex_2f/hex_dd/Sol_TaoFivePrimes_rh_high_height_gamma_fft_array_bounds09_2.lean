-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds09
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.072646+00:00
-- url     : https://prove2.me/submissions/602b0c71-67bd-485f-a344-10c5b3b1c6c9

import Mathlib
import Definitions.hex_10.hex_66.Def_TaoFivePrimes_RHHighFFTInputR09
import Definitions.hex_a5.hex_c7.Def_TaoFivePrimes_RHHighFFTInputI09
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR09.rows,RHHighFFTInputI09.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
