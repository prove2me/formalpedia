-- Prove2me | solution 1 for SphereOddDegree.mvShortComplex_degreewise_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:57.753365+00:00
-- url     : https://prove2.me/submissions/3047cc21-c698-427b-ae50-ff2787afafcd

import Mathlib
import Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
import Definitions.hex_ea.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsQuasiIso
import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits TopologicalSpace
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace SphereOddDegree
theorem _root_.solution (U V : Opens X) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) k).mapShortComplex.obj
      (mvShortComplex R U V hUV)).ShortExact :=
  ShortComplex.shortExact_of_iso (mvEvalIso R U V hUV k).symm (mvSplitting R U V hUV k).shortExact
end SphereOddDegree
