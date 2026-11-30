-- Prove2me | Definitions.hex_39.hex_94.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteB
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T14:02:37.441299+00:00
-- url     : https://prove2.me/theorems/3994a351-844a-5604-8466-cd1846baa74f
-- title:
--   Stable Full Collar Route B
-- statement:
--   Definitions and structural lemmas for Stable Full Collar Route B, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteB.lean

import Definitions.hex_94.hex_6b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
import Definitions.hex_e1.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBStepsOneToSix
set_option autoImplicit true
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace StableFullCollarRouteB
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
variable {p : Nat}
noncomputable abbrev baseData
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) :
    FullCollarOriginMarginData hp H A₀ A₁ :=
  fullCollarOriginMarginData_affinePullback hp F₀ F₁ H A₀ A₁
structure GeometricInput
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) : Prop where
  frozenSupportSafe : FrozenPositiveSupportRaySafe hp
    (baseData hp F₀ F₁ H A₀ A₁).collar.cells
    (baseData hp F₀ F₁ H A₀ A₁).assignment
  facetPolynomialsNonzero : AllRestrictedFacetPolynomialsNonzero hp
    (baseData hp F₀ F₁ H A₀ A₁).collar.cells
    (baseData hp F₀ F₁ H A₀ A₁).assignment
end StableFullCollarRouteB
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


