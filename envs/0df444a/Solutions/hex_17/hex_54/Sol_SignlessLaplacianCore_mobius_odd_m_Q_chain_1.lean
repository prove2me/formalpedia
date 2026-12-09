-- Prove2me | solution 1 for SignlessLaplacianCore.mobius_odd_m_Q_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:29.316221+00:00
-- url     : https://prove2.me/submissions/1b7f07a6-75ec-492b-ad45-bf960d20a35a

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (m : Nat) :
    2 ∣ 2 * chebV m := by
  exact Nat.dvd_mul_right 2 _
