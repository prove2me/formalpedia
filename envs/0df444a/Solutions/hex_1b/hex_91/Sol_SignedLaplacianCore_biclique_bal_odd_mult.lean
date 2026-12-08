-- Prove2me | solution 1 for SignedLaplacianCore.biclique_bal_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:02:50.690748+00:00
-- url     : https://prove2.me/submissions/69b53663-6dd3-4f9e-9190-1ce4b437fe36

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (a : Nat) (ha : 3 ≤ a) :
    4 + (2 * a - 5) + 1 = 2 * a := by
  omega
