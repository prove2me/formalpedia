-- Prove2me | solution 2 for TaoFivePrimes.fft_input_bounds_chunk6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:43.749993+00:00
-- url     : https://prove2.me/submissions/b0a7b6ad-49c0-468c-afdb-c4251bad3e8b

import Definitions.hex_d2.hex_c2.Def_TaoFivePrimes_RHHighFFTInputR20
import Definitions.hex_b2.hex_5c.Def_TaoFivePrimes_RHHighFFTInputI20
import Definitions.hex_70.hex_52.Def_TaoFivePrimes_RHHighFFTInputR21
import Definitions.hex_de.hex_82.Def_TaoFivePrimes_RHHighFFTInputI21
import Definitions.hex_76.hex_cb.Def_TaoFivePrimes_RHHighFFTInputR22
import Definitions.hex_8f.hex_dd.Def_TaoFivePrimes_RHHighFFTInputI22
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ rows ∈ [RHHighFFTInputR20.rows,RHHighFFTInputI20.rows,RHHighFFTInputR21.rows,RHHighFFTInputI21.rows,RHHighFFTInputR22.rows,RHHighFFTInputI22.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by
  first | rfl | decide
