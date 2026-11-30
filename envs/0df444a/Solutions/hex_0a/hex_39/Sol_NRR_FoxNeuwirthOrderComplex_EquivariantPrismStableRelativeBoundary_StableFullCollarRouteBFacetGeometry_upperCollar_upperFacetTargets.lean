-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry.upperCollar_upperFacetTargets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:06.685518+00:00
-- url     : https://prove2.me/submissions/cd589c1a-9923-4651-8502-d0a7a22968be

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_a7.hex_d7.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Theorems.hex_09.hex_75.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBFacetGeometry_build_lowerFacetTargets
import Theorems.hex_bc.hex_e8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFacetTargetComposition_upperFacetTargets_reverse


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollarComposeDescribed
open CompatibleRefinedChartHomotopy
open CompatibleRefinedChartHomotopyPrism
open ChartMapCollarRepresentation
open EndpointStackIteratedAffinePullback
open RelativeSubdivisionEndpointCollar
open RelativeCollarMiddlePrismEndpoints
open StableFullCollarOriginMargin
open StableFullCollarConstructionAffinePullback
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open RouteBEndpointFacetTargets
open RouteBFacetTargetComposition
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.RouteB
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
theorem _root_.solution
    (hp : Nat.Prime p)
    {F0 F1 : ZeroFreeMap hp}
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map)
    (L : Nat) :
    UpperFacetTargets hp (upperCollar hp A0 A1 L).cells
      (upperAssignment hp A0 A1 L) :=
  castEndpoint_property
    (P := fun _ _ D b => UpperFacetTargets hp D.cells b)
    (upperLevel_eq A0 A1 L) rfl
    (reverseEndpointCollar
      (positiveWitness hp A1.toRegularApproximation.level
        (upperStackIndex A0 A1 L)).collar)
    (reverseAssignment
      (positiveWitness hp A1.toRegularApproximation.level
        (upperStackIndex A0 A1 L)).collar.cells
      (build hp A1.toRegularApproximation (upperStackIndex A0 A1 L)).assignment)
    (upperFacetTargets_reverse hp
      (positiveWitness hp A1.toRegularApproximation.level
        (upperStackIndex A0 A1 L)).collar.cells
      (build hp A1.toRegularApproximation (upperStackIndex A0 A1 L)).assignment
      (build_lowerFacetTargets hp A1 (upperStackIndex A0 A1 L)))
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBFacetGeometry
