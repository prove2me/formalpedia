-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry.fineFullCollarData_frozenPositiveSupportRaySafe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:24.405812+00:00
-- url     : https://prove2.me/submissions/6539805c-37f3-4187-a203-d1a26f214e96

import Definitions.hex_39.hex_94.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
import Definitions.hex_7f.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFrozenSupportGeometry
import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Theorems.hex_18.hex_d5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBGeometry_fullCollar_frozenPositiveSupportRaySafe

set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry
open RefinedAffineMap
open EquivariantCoordinateHomotopy
open ExplicitAffineRelativeCollar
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
open RouteBFrozenSupportGeometry
open AffinePositiveRayBoundary
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry
theorem _root_.solution
    (hp : Nat.Prime p)
    (F0 F1 : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F0 F1)
    (A0 : StableRegularApproximation hp F0.map)
    (A1 : StableRegularApproximation hp F1.map) :
    ExplicitAffineRelativeCollar.RouteB.FrozenPositiveSupportRaySafe hp
      (fineFullCollarData hp F0 F1 H A0 A1).collar.cells
      (fineFullCollarData hp F0 F1 H A0 A1).assignment :=
  fullCollar_frozenPositiveSupportRaySafe hp F0 F1 H A0 A1
    (middleRefinement hp F0 F1 H A0 A1)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarRouteBGeometry
