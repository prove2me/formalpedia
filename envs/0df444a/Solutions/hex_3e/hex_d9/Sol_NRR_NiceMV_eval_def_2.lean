-- Prove2me | solution 2 for NRR.NiceMV.eval_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:45.416152+00:00
-- url     : https://prove2.me/submissions/dac220f4-f8cf-4916-947e-a828fae2ac22

import Mathlib
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.eval x y = φ.evalMap (x, y) := by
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
  | (try unfold eval; try unfold evalMap; first | rfl | simp_all | ring | omega | grind | aesop)
