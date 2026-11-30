-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.childFamilyMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:20:17.407827+00:00
-- url     : https://prove2.me/submissions/8adbfe7b-9881-4a31-86cf-9709ec0f81c3

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy

set_option autoImplicit true
open NRR
open Geometry
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval) (x : Realization p) :
    childFamilyMap hp hA phi (z, x) = childMap hp hA phi z x := rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
