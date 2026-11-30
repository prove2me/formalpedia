-- Prove2me | Definitions.hex_81.hex_1e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:57:09.002+00:00
-- url     : https://prove2.me/theorems/811e9054-17a8-52e7-bf00-077283a3d2d4
-- title:
--   Route BFacet Witness Realization
-- statement:
--   Definitions and structural lemmas for Route BFacet Witness Realization, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean

import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
set_option autoImplicit true
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open Parameters
open Polynomials
open RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
def LocalTargetRespectsFrozen
    (base : Assignment hp C) (q : C.Cell)
    (target : Fin (p + 1) → Fin p → Real) : Prop :=
  ∀ (i : Fin (p + 1)) (j : Fin p),
    IsFrozenParameter hp C (localParameter hp C q i j) →
      target i j = base (localParameter hp C q i j)
noncomputable def localTargetMove
    (base : Assignment hp C) (q : C.Cell)
    (target : Fin (p + 1) → Fin p → Real) :
    MovableParameter hp C → Real :=
  fun s =>
    if h : ∃ z : Fin (p + 1) × Fin p,
        localParameter hp C q z.1 z.2 = s.1 then
      target (Classical.choose h).1 (Classical.choose h).2
    else
      base s.1
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


