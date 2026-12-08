-- Prove2me | solution 2 for NRR.SignedInterval.continuous_vertical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:47.071487+00:00
-- url     : https://prove2.me/submissions/ff40a467-bccd-40c7-9309-1793ad067ff1

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (vertical X x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold vertical; first | fun_prop | continuity | measurability | simp_all | aesop)
