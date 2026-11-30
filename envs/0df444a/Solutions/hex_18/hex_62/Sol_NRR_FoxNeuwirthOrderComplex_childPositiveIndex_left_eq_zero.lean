-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.childPositiveIndex_left_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:04.567128+00:00
-- url     : https://prove2.me/submissions/bfb40036-e398-4fcb-a6f8-20bb8af50205

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_56.hex_76.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_positiveLocalZeroIndex_eq_zero_of_vertex_neg
import Theorems.hex_03.hex_ab.Thm_NRR_FoxNeuwirthOrderComplex_childCoordinateVertexMap_left_neg
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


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
    AffinePrismObstruction.positiveIndex hp
      (childCoordinateVertexMap hp hA phi (C, SignedInterval.left)) = 0 := by
  funext q
  exact CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_zero_of_vertex_neg
    hp _ (childCoordinateVertexMap_left_neg hp hA phi C) _
end NRR.FoxNeuwirthOrderComplex
