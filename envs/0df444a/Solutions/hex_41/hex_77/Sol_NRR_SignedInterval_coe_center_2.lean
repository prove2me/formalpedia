-- Prove2me | solution 2 for NRR.SignedInterval.coe_center
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:18.148002+00:00
-- url     : https://prove2.me/submissions/8e48c9bb-d597-4df2-9b3e-b4951c254616

import Mathlib
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : ((center : SignedInterval) : ℝ) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
