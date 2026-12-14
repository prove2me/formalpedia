-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_fft_array_bounds07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.305953+00:00
-- url     : https://prove2.me/submissions/520873f1-d24e-46d5-9844-ff4a83af9c6f

import Mathlib
import Definitions.hex_14.hex_3a.Def_TaoFivePrimes_RHBatch01FFTInputR07
import Definitions.hex_cc.hex_de.Def_TaoFivePrimes_RHBatch01FFTInputI07
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHBatch01FFTInputR07.rows,RHBatch01FFTInputI07.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
