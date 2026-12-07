-- Prove2me | solution 2 for GlobalTheory.CartierDual.map_map_bidual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:12.457763+00:00
-- url     : https://prove2.me/submissions/43e39df7-66ce-4c78-b39e-9b850c0f69cd

import Mathlib
import Definitions.hex_b8.hex_9d.Def_ReciprocityTheory_DualLattices_RidConvolutionDerivation
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
open GlobalTheory
open GlobalTheory.CartierDual
variable {R H K L : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [Semiring K] [Bialgebra R K] [Module.Finite R K] [Module.Projective R K]
  [Semiring L] [Bialgebra R L] [Module.Finite R L] [Module.Projective R L]
theorem solution (f : H →ₐc[R] K) (a : H) :
    map (map f) (bidual R H a) = bidual R K (f a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
