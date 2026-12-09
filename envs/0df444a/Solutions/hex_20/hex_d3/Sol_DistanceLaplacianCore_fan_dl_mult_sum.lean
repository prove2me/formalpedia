-- Prove2me | solution 1 for DistanceLaplacianCore.fan_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:59:13.865436+00:00
-- url     : https://prove2.me/submissions/420e69af-b0cb-4183-9f3b-6ee866e26f42

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (n : Nat) (hn : 2 ≤ n) :
    (n - 1) + 1 + 1 = n + 1 := by
  omega
