-- Prove2me | solution 2 for IntegralResistanceCore.block_cut_order_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:15:41.3168+00:00
-- url     : https://prove2.me/submissions/409fd1f0-ee0f-4439-a0f1-616c2d97fbef

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (N1 N2 : Nat) (h1 : 1 ≤ N1) (h2 : 1 ≤ N2) :
    (N1 + N2 - 1) - 1 = (N1 - 1) + (N2 - 1) := by
  omega
