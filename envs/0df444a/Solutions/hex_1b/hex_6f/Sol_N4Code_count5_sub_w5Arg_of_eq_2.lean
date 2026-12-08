-- Prove2me | solution 2 for N4Code.count5_sub_w5Arg_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:52:33.468978+00:00
-- url     : https://prove2.me/submissions/7c716572-ae35-46cf-9fde-8c2bf6d0952c

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (C : Code n) (w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (heq : count C 6 + 2 * w5Arg C w6 = count C 5 + 2 * w6) :
    count C 5 - w5Arg C w6 = (count C 5 + count C 6) / 2 - w6 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold count; try unfold w5Arg; first | tauto | simp_all | grind | aesop)
