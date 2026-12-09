-- Prove2me | solution 1 for FrontierF133.crown_dist_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:28:02.686817+00:00
-- url     : https://prove2.me/submissions/fe5a47a5-3e90-4937-9e81-7ff99b14afbe

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (n : Nat) (hn : 4 ≤ n) :
    2 + (n - 3) + 2 + (n - 1) = 2 * n := by omega
