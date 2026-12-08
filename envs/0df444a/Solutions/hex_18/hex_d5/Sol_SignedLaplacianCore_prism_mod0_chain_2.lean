-- Prove2me | solution 2 for SignedLaplacianCore.prism_mod0_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:05:40.848377+00:00
-- url     : https://prove2.me/submissions/0aa4cdaf-e62b-4eca-bfbd-c2225c13d4ad

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (r : Nat) :
    2 ∣ (2 * chebC (2 * r)) :=
  Nat.dvd_mul_right 2 (chebC (2 * r))
