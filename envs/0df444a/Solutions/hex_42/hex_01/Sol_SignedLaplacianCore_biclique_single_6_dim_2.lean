-- Prove2me | solution 2 for SignedLaplacianCore.biclique_single_6_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:03:58.268961+00:00
-- url     : https://prove2.me/submissions/cdd7d823-4728-4afc-81ca-f470479579d5

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (a b : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (a - 3) + (b - 3) + 6 = a + b := by
  omega
