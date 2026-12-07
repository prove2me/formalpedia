-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.resM_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:24:31.624426+00:00
-- url     : https://prove2.me/submissions/a1db4b2c-9b15-4ebb-9f45-6b292434d8a9

import Mathlib
import Definitions.hex_7e.hex_93.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ModulesTensor
import Definitions.hex_9d.hex_1e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory Opposite TensorProduct AlgebraicGeometry TopologicalSpace
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
theorem solution (P : PMod X) {U V : X.Opens} (h : V ≤ U) (x y : P.obj (op U)) :
    resM P h (x + y) = resM P h x + resM P h y := by 
  exact map_add _ x y
