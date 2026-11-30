-- Prove2me | Definitions.hex_07.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpointsCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:10:51.097936+00:00
-- url     : https://prove2.me/theorems/073b9ee5-9826-5711-9796-492cefc2a806
-- title:
--   Relative Collar Middle Prism Endpoints Core
-- statement:
--   Definitions and structural lemmas for Relative Collar Middle Prism Endpoints Core, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeCollarMiddlePrismEndpointsCore.lean

import Definitions.hex_26.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrism
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
namespace NRR
open SphereOddDegree
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace RelativeCollarMiddlePrismEndpointsCore
open EndpointFaceRefinement
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismVertexParameters
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open ExplicitAffineRelativeCollar
open RelativeCollarMiddlePrism
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
def lowerStaircaseIndex (hp : Nat.Prime p) : Fin p :=
  ⟨p - 1, by
    have hp0 := hp.pos
    omega⟩
noncomputable def lowerPrismCell
    (hp : Nat.Prime p) (N L : Nat)
    (q : TopCell hp N) (eta : RefinementWord p L) : PrismCell hp N L :=
  ((q, lowerStaircaseIndex hp),
    liftBoundaryRefinementWord L (Fin.last p) eta)
noncomputable def upperPrismCell
    (hp : Nat.Prime p) (N L : Nat)
    (q : TopCell hp N) (eta : RefinementWord p L) : PrismCell hp N L :=
  ((q, (⟨0, hp.pos⟩ : Fin p)), liftBoundaryRefinementWord L 0 eta)
noncomputable def lowerOccurrence
    (hp : Nat.Prime p) (N L : Nat)
    (q : TopCell hp N) (eta : RefinementWord p L) :
    (RelativeCollarMiddlePrism.cellSystem hp N L).FacetOccurrence :=
  (lowerPrismCell hp N L q eta, endpointOmittedPrime L (Fin.last p))
noncomputable def upperOccurrence
    (hp : Nat.Prime p) (N L : Nat)
    (q : TopCell hp N) (eta : RefinementWord p L) :
    (RelativeCollarMiddlePrism.cellSystem hp N L).FacetOccurrence :=
  (upperPrismCell hp N L q eta, endpointOmittedPrime L 0)
end RelativeCollarMiddlePrismEndpointsCore
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


