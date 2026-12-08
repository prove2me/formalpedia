-- Prove2me | solution 3 for NRR.NiceMV.zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:46.795077+00:00
-- url     : https://prove2.me/submissions/34d7784b-2b6f-460e-afe8-961d67760a95

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) (x : X) (y : SignedInterval) :
    φ.Zero x y ↔ φ.eval x y = 0 := by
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
  | (try unfold eval; first | rfl | simp_all | ring | omega | grind | aesop)
