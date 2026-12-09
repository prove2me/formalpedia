-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t06_pg_laplacian_exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:47:26.534157+00:00
-- url     : https://prove2.me/submissions/726775d0-1b6f-4d9a-b854-7d6ff9f4ead4

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (v : Nat) (hv : v >= 3) :
    (v + 1) + (v - 3) + 1 + 1 = 2 * v := by omega
