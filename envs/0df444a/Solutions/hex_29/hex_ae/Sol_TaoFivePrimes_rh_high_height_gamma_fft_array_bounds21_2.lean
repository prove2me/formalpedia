-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.758597+00:00
-- url     : https://prove2.me/submissions/104b764b-41e2-4d3e-9b9c-d84959014b34

import Mathlib
import Definitions.hex_70.hex_52.Def_TaoFivePrimes_RHHighFFTInputR21
import Definitions.hex_de.hex_82.Def_TaoFivePrimes_RHHighFFTInputI21
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR21.rows,RHHighFFTInputI21.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
