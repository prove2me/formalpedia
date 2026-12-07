-- Prove2me | solution 3 for Reformulated.TransposeInverseTheory.coe_transposeInv_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:00.084668+00:00
-- url     : https://prove2.me/submissions/efcf38a8-da67-4b89-9a66-911811f57985

import Mathlib
import Definitions.hex_e8.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_TransposeInverse_TransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Reformulated Reformulated.TransposeInverseTheory
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
theorem solution (g : GL n R) :
    (((transposeInv g)⁻¹ : GL n R) : Matrix n n R) = (g : Matrix n n R)ᵀ := by 
  rfl
