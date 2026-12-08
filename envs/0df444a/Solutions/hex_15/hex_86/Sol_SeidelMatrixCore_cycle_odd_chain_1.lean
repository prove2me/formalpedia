-- Prove2me | solution 1 for SeidelMatrixCore.cycle_odd_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:12:21.969005+00:00
-- url     : https://prove2.me/submissions/7259b00c-7658-4b91-a746-c07009296a32

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (d z : Nat) :
    Nat.gcd d z ∣ z :=
  Nat.gcd_dvd_right d z
