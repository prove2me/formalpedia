-- Prove2me | solution 1 for SignlessLaplacianCore.mobius_even_m_Q_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:31.600381+00:00
-- url     : https://prove2.me/submissions/0006e993-b561-43c0-8121-afb36b9f27c1

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (m : Nat) :
    4 * chebV m ∣ 12 * chebV m := by
  exact ⟨3, by omega⟩
