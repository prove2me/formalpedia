-- Prove2me | solution 1 for SignlessLaplacianCore.turan_Q_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:17:37.725456+00:00
-- url     : https://prove2.me/submissions/1e7c05c4-7363-4473-9828-19263d27f84b

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n m : Nat) :
    (n - 1) ∣ (n - 1) * m := by
  exact Nat.dvd_mul_right _ _
