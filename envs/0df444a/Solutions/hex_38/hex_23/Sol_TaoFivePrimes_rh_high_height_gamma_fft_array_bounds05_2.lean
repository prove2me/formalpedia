-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.134307+00:00
-- url     : https://prove2.me/submissions/48a4ed27-81f3-4e65-a011-0b597f6dceeb

import Mathlib
import Definitions.hex_5f.hex_bc.Def_TaoFivePrimes_RHHighFFTInputR05
import Definitions.hex_1c.hex_f4.Def_TaoFivePrimes_RHHighFFTInputI05
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR05.rows,RHHighFFTInputI05.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
