-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_fft_array_bounds01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.252224+00:00
-- url     : https://prove2.me/submissions/5a259a28-47c3-43fe-ae6d-c6a1f2c53567

import Mathlib
import Definitions.hex_ed.hex_db.Def_TaoFivePrimes_RHHighFFTInputR01
import Definitions.hex_57.hex_35.Def_TaoFivePrimes_RHHighFFTInputI01
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows∈[RHHighFFTInputR01.rows,RHHighFFTInputI01.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
