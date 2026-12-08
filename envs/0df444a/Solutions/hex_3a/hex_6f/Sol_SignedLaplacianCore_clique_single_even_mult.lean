-- Prove2me | solution 1 for SignedLaplacianCore.clique_single_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:00:18.455891+00:00
-- url     : https://prove2.me/submissions/0166a36d-8c76-4e15-bae7-3bb1831dcc2c

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n : Nat) (hn : 4 ≤ n) :
    1 + 2 + (n - 4) + 1 = n := by
  omega
