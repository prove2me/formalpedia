-- Prove2me | Definitions.hex_78.hex_2b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBComplete
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T14:19:03.526459+00:00
-- url     : https://prove2.me/theorems/782b0252-5712-548f-a3f5-0dd805034ebb
-- title:
--   Stable Full Collar Route BComplete
-- statement:
--   Definitions and structural lemmas for Stable Full Collar Route BComplete, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarRouteBComplete.lean

import Definitions.hex_4e.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBGeometry
import Definitions.hex_61.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBFacetGeometry
import Theorems.hex_77.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_safePerturbationBall
import Theorems.hex_f7.hex_04.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarRouteBFacetGeometry_baseData_allRestrictedFacetPolynomialsNonzero

set_option autoImplicit true
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace StableFullCollarRouteBComplete
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericPerturbation
open StableFullCollarOriginMargin
open StableFullCollarOriginMarginAffinePullback
open StableFullCollarRouteB
open StableFullCollarRouteBGeometry
open StableFullCollarRouteBFacetGeometry
variable {p : Nat}
theorem safePerturbationBall_affinePullback
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps) :
    Nonempty (SafePerturbationBall hp
      (baseData hp F₀ F₁ H A₀ A₁).collar.cells
      (baseData hp F₀ F₁ H A₀ A₁).assignment eps
      (baseData hp F₀ F₁ H A₀ A₁).margin) :=
  exists_safePerturbationBall hp
    (baseData hp F₀ F₁ H A₀ A₁).collar.cells
    (baseData hp F₀ F₁ H A₀ A₁).assignment
    heps
    (baseData hp F₀ F₁ H A₀ A₁).margin_pos
    (baseData_allRestrictedFacetPolynomialsNonzero hp F₀ F₁ H A₀ A₁)
noncomputable def chosenSafePerturbationBall_affinePullback
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map)
    {eps : Real} (heps : 0 < eps) :
    SafePerturbationBall hp
      (baseData hp F₀ F₁ H A₀ A₁).collar.cells
      (baseData hp F₀ F₁ H A₀ A₁).assignment eps
      (baseData hp F₀ F₁ H A₀ A₁).margin :=
  Classical.choice
    (safePerturbationBall_affinePullback hp F₀ F₁ H A₀ A₁ heps)
end StableFullCollarRouteBComplete
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


