-- Prove2me | solution 1 for Hodge1Core.wheel_odd_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:18:59.984962+00:00
-- url     : https://prove2.me/submissions/e859259d-eaf0-431a-96c5-631c53e04747

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) :
    Nat.gcd (n + 1) (luc n) ∣ luc n :=
  Nat.gcd_dvd_right (n + 1) (luc n)
