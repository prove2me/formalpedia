-- Prove2me | solution 1 for SphereOddDegree.mvHomology_exact_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:19.740555+00:00
-- url     : https://prove2.me/submissions/738de897-d42b-4058-a2e9-163f9e606eb2

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris

set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (U V : Opens X) (hUV : U ⊔ V = ⊤) (i : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).f i)
      (HomologicalComplex.homologyMap (mvShortComplex R U V hUV).g i)
      (by rw [← HomologicalComplex.homologyMap_comp, (mvShortComplex R U V hUV).zero,
        HomologicalComplex.homologyMap_zero])).Exact :=
  (mvShortExact R U V hUV).homology_exact₂ i
end SphereOddDegree
