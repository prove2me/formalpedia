-- Prove2me | solution 3 for NRR.NiceMV.continuous_eval_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.614026+00:00
-- url     : https://prove2.me/submissions/b94401d2-0804-46c3-b48a-1cc884205799

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) :
    Continuous fun x : X => φ.eval x SignedInterval.right := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold eval; try unfold SignedInterval.right; first | fun_prop | continuity | measurability | simp_all | aesop)
