-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.337659+00:00
-- url     : https://prove2.me/submissions/c93f5b10-339b-425e-9f25-68aafce81ad8

import Mathlib
import Definitions.hex_bc.hex_66.Def_TaoFivePrimes_RHBatch01FFTInputR06
import Definitions.hex_4a.hex_9a.Def_TaoFivePrimes_RHBatch01FFTInputI06
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR06.rows,RHBatch01FFTInputI06.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
