-- Prove2me | solution 2 for SignlessLaplacianCore.mobius_odd_m_Q_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:22:51.401582+00:00
-- url     : https://prove2.me/submissions/fe066300-3ae6-489b-8fb5-db021bdbb0e0

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (m : Nat) :
    2 ∣ 2 * chebV m :=
  Nat.dvd_mul_right 2 (chebV m)
