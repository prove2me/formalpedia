-- Prove2me | solution 3 for Formalism.TwoAdicCyclotomicDecomposition.iota_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:21.603887+00:00
-- url     : https://prove2.me/submissions/b607bc06-0e1c-4d4d-baff-e995a0b2c5f5

import Mathlib
import Definitions.hex_3c.hex_86.Def_Formalism_TameInertiaTowers_StatementGroup
import Definitions.hex_37.hex_31.Def_Formalism_TameInertiaTowers_CentralOrderTwo_TwoAdic
import Definitions.hex_b7.hex_f8.Def_Formalism_TameInertiaTowers_CentralOrderTwo_NegOneNeOneUnitsZmodFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TwoAdicCyclotomicDecomposition
theorem solution (n : ℕ) : iota n 1 = 1 := by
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
  | (try unfold iota; first | rfl | simp_all | ring | omega | grind | aesop)
