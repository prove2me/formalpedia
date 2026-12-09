-- Prove2me | solution 1 for SignlessLaplacianCore.odd_prism_Q_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:33.945046+00:00
-- url     : https://prove2.me/submissions/f2f5b68c-2746-4583-bb5d-754f826df79f

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (k : Nat) :
    chebU k ∣ 24 * chebU k := by
  exact Nat.dvd_mul_left _ 24
