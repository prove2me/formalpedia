-- Prove2me | solution 1 for SignedLaplacianCore.unicyclic_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:53:15.746939+00:00
-- url     : https://prove2.me/submissions/26aaa7cb-c4a8-4aac-9590-79b26b0ea999

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n : Nat) (hn : 3 ≤ n) :
    (n - 1) + 1 = n := by
  omega
