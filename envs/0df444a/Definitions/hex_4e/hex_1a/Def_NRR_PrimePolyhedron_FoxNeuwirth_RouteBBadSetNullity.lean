-- Prove2me | Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:49:30.845504+00:00
-- url     : https://prove2.me/theorems/4e1ae7e0-c5c5-5724-8433-95097e66483c
-- title:
--   Route BBad Set Nullity
-- statement:
--   Definitions and structural lemmas for Route BBad Set Nullity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBBadSetNullity.lean

import Definitions.hex_28.hex_b6.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
set_option autoImplicit true
namespace NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
structure MixedFaceBadSetNullCertificate
    (base : Assignment hp C) (κ : MixedFaceCase hp C) : Prop where
  volume_eq_zero :
    MeasureTheory.volume (mixedFaceBadSet hp C base κ) = 0
noncomputable def allMixedFaceCases : Finset (MixedFaceCase hp C) :=
  Finset.univ
def HasNullElimination
    (base : Assignment hp C) (κ : MixedFaceCase hp C) : Prop :=
  MeasureTheory.volume (mixedFaceBadSet hp C base κ) = 0
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


