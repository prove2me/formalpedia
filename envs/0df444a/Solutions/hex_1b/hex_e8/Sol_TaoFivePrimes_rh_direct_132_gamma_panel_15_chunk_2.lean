-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_15_chunk_2
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:19:23.586679+00:00
-- url     : https://prove2.me/submissions/66c8d87e-9900-4945-a160-6222d5e28faa

import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Definitions.hex_59.hex_0d.Def_TaoFivePrimes_RHDirect132GammaData3
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ m : Fin 20,
    (RHDirect132Integer.gammaRe 15 (40+m.val),
      RHDirect132Integer.gammaIm 15 (40+m.val)) =
      ((TaoFivePrimes_RHDirect132GammaData3.getD 3 []).getD (40+m.val) (0,0)) := by
  decide +kernel
