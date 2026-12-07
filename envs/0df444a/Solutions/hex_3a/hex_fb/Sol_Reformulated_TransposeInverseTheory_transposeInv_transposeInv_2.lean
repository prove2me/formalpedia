-- Prove2me | solution 2 for Reformulated.TransposeInverseTheory.transposeInv_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:57.833489+00:00
-- url     : https://prove2.me/submissions/549f0f9d-92d5-4d78-82e8-11ab13775406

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
    transposeInv (transposeInv g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
