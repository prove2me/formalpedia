-- Prove2me | Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:39:09.980417+00:00
-- url     : https://prove2.me/theorems/ec3671c5-9389-5577-b565-8d20dd54c72d
-- title:
--   Route BMovable Parameter Space
-- statement:
--   Definitions and structural lemmas for Route BMovable Parameter Space, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMovableParameterSpace.lean

import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Mathlib.Topology.Algebra.Module.FiniteDimension
set_option autoImplicit true
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
abbrev MovableParameterSpace := MovableParameter hp C → Real
noncomputable def baseMovableParameters
    (base : Assignment hp C) : MovableParameterSpace hp C :=
  movableRestriction hp C base
noncomputable def assignmentOfMovableParameters
    (base : Assignment hp C) (x : MovableParameterSpace hp C) : Assignment hp C :=
  replaceMovable hp C base x
noncomputable def replaceCoordinate
    (x : MovableParameterSpace hp C) (q : MovableParameter hp C) (r : Real) :
    MovableParameterSpace hp C :=
  Function.update x q r
def MovableClose
    (x y : MovableParameterSpace hp C) (ε : Real) : Prop :=
  ∀ q, |x q - y q| < ε
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open Parameters
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


