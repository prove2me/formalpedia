-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.center_duality_sign_flip_antisymmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:54:45.577682+00:00
-- url     : https://prove2.me/submissions/f71673e2-945a-432d-93ec-eab824d566b1

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (L : Int) (hL : 0 < L) :
    let dDec := L - 0
    let dConf := 0 - L
    0 < dDec ∧ dConf < 0 ∧ dDec - dConf = 2 * L := by
  intro dDec dConf
  simp only [dDec, dConf]
  omega
