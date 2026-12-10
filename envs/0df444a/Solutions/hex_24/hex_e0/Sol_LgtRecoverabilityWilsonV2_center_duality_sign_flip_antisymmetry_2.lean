-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.center_duality_sign_flip_antisymmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:59:36.835478+00:00
-- url     : https://prove2.me/submissions/5ecedb44-cd1d-4177-bb92-9672c5a7aa63

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (L : Int) (hL : 0 < L) :
    let dDec := L - 0
    let dConf := 0 - L
    0 < dDec ∧ dConf < 0 ∧ dDec - dConf = 2 * L := by
  omega
