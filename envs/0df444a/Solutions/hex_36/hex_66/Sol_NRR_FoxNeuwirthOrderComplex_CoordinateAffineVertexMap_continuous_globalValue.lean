-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap.continuous_globalValue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:12.9437+00:00
-- url     : https://prove2.me/submissions/1cc8cf89-6cd1-4329-97f8-75b449acb1fb

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp


set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
namespace NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
theorem _root_.solution
    (F : CoordinateAffineVertexMap p) :
    Continuous F.globalValue := by
  exact continuous_pi fun i =>
    continuous_finsetSum _ fun c _ =>
      ((continuous_apply c).comp continuous_subtype_val).mul continuous_const
end NRR.FoxNeuwirthOrderComplex.CoordinateAffineVertexMap
