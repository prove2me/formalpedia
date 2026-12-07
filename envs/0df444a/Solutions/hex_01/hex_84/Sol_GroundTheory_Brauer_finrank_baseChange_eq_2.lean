-- Prove2me | solution 2 for GroundTheory.Brauer.finrank_baseChange_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:42.07658+00:00
-- url     : https://prove2.me/submissions/a9c6a566-2411-402a-8cd9-2d60917c91ef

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
