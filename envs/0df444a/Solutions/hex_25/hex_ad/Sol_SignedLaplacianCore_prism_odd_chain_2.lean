-- Prove2me | solution 2 for SignedLaplacianCore.prism_odd_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:05:29.51298+00:00
-- url     : https://prove2.me/submissions/ab08a9bd-0f4d-4305-b480-1737f2f6de44

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (r : Nat) :
    chebB r ∣ (24 * chebB r) :=
  Nat.dvd_mul_left (chebB r) 24
