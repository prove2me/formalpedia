-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.194602+00:00
-- url     : https://prove2.me/submissions/447966e3-5a1e-4723-aa7e-9b14e25a5902

import Mathlib
import Definitions.hex_47.hex_a0.Def_TaoFivePrimes_RHHighFFTInputR02
import Definitions.hex_e1.hex_77.Def_TaoFivePrimes_RHHighFFTInputI02
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR02.rows,RHHighFFTInputI02.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
