-- Prove2me | solution 2 for SignedLaplacianCore.prism_mod2_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:05:17.982318+00:00
-- url     : https://prove2.me/submissions/bf807151-a3c1-4737-bfdc-c969416cb9b7

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (r : Nat) :
    (8 * r + 2) + 2 = 2 * (4 * r + 2) := by
  omega
