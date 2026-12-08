-- Prove2me | solution 3 for GroundTheory.Brauer.finrank_baseChange_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:40.725285+00:00
-- url     : https://prove2.me/submissions/2c3b71d3-af29-47f2-afa8-6e49909e6545

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct Algebra.TensorProduct
variable (K L A : Type*) [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A]
theorem solution : Module.finrank L (L ⊗[K] A) = Module.finrank K A := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Module.finrank; first | rfl | ring | abel | norm_num | simp_all | grind)
