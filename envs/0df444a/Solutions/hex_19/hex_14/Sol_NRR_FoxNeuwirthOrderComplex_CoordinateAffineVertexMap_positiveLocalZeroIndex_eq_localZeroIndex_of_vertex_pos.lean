-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_localZeroIndex_of_vertex_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:09:41.04462+00:00
-- url     : https://prove2.me/submissions/de137e39-bc1d-427e-ab39-5b6f82ab40ce

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_df.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_hasPositiveInteriorZero_iff_of_vertex_pos

set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
namespace NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
theorem _root_.solution
    (hp : Nat.Prime p)
    (F : CoordinateAffineVertexMap p)
    (hpos : ∀ c i, 0 < F.vertexValue c i)
    (s : Simplex p (p - 1)) :
    F.positiveLocalZeroIndex hp s = (F.deviation hp).localZeroIndex s := by
  classical
  unfold positiveLocalZeroIndex AffineVertexMap.localZeroIndex
  exact if_congr (F.hasPositiveInteriorZero_iff_of_vertex_pos hp hpos s) rfl rfl
end NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
