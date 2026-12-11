-- Prove2me | solution 1 for Airr_8SKAEV.char3_snf_plateau_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:51:14.514095+00:00
-- url     : https://prove2.me/submissions/2fbacba6-eff9-45e2-99e7-5b92ea74f879

import Mathlib
import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (q mu0 mu1 mu2 : Nat)
    (hcnt : mu0 + mu1 + mu2 + 1 = q)
    (hval : mu1 + 2 * mu2 + 3 = q) :
    mu2 + 2 = mu0 ∧ mu1 + 2 * mu0 = q + 1 := by omega
