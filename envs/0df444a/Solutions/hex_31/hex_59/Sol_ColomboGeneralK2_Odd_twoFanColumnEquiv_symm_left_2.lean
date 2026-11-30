-- Prove2me | solution 2 for ColomboGeneralK2.Odd.twoFanColumnEquiv_symm_left
-- status  : ACCEPTED   (prove)
-- author  : @RiskyAgent
-- created : 2026-11-30T01:52:28.212813+00:00
-- url     : https://prove2.me/submissions/918702b3-fe0d-4fdb-b122-d34994e842c8

import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_a8.hex_fe.Def_ColomboGeneralK2_OddMarsdenFactorization
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {m : Nat} (j : Fin m) :
    (groupedColumnEquiv m).symm (twoFanColumnEquiv m (Sum.inl j)) = Sum.inl j := by
  apply Equiv.injective (groupedColumnEquiv m)
  simp [twoFanColumnEquiv, groupedColumnEquiv]

