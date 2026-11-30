-- Prove2me | Definitions.hex_7f.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFrozenSupportGeometry
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBFrozenSupportGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:57:30.877746+00:00
-- url     : https://prove2.me/theorems/7f040393-9909-5d63-a971-d11d8d9130e8
-- title:
--   Route BFrozen Support Geometry
-- statement:
--   Definitions and structural lemmas for Route BFrozen Support Geometry, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean

import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace RouteBFrozenSupportGeometry
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open EndpointStackIteratedAffinePullback
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
def LowerPositiveSupportRaySafe
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (w : StandardSimplex p)
      (i j : Fin (p + 1)), i ≠ j →
    (∀ r : Fin (p - 1),
      deviation hp (affineValue (localVertexMap hp C a q) w) r = 0) →
    0 < mean hp (affineValue (localVertexMap hp C a q) w) →
    (∀ k : Fin (p + 1), 0 < w k → (C.vertex q k).time.1 = 0) →
    ¬ (w i = 0 ∧ w j = 0)
def UpperPositiveSupportRaySafe
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (w : StandardSimplex p)
      (i j : Fin (p + 1)), i ≠ j →
    (∀ r : Fin (p - 1),
      deviation hp (affineValue (localVertexMap hp C a q) w) r = 0) →
    0 < mean hp (affineValue (localVertexMap hp C a q) w) →
    (∀ k : Fin (p + 1), 0 < w k → (C.vertex q k).time.1 = 1) →
    ¬ (w i = 0 ∧ w j = 0)
end RouteBFrozenSupportGeometry
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


