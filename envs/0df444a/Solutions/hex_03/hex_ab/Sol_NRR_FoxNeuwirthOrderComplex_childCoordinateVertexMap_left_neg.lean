-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.childCoordinateVertexMap_left_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:31.687453+00:00
-- url     : https://prove2.me/submissions/3942955d-4195-4df2-a48f-c4e1e16da9e1

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_6a.hex_05.Thm_NRR_NiceMV_eval_left_neg


set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
namespace NRR.FoxNeuwirthOrderComplex
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (C : BodySpace K A) :
    ∀ c i, (childCoordinateVertexMap hp hA phi (C, SignedInterval.left)).vertexValue c i < 0 := by
  intro c i
  exact phi.eval_left_neg _
end NRR.FoxNeuwirthOrderComplex
