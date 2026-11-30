-- Prove2me | Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:50:10.956913+00:00
-- url     : https://prove2.me/theorems/ba642316-9589-5954-8aff-34583f89b579
-- title:
--   Route BVector Fiber Elimination
-- statement:
--   Definitions and structural lemmas for Route BVector Fiber Elimination, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean

import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Mathlib.MeasureTheory.Measure.Prod
set_option autoImplicit true
namespace NRR
open MeasureTheory
open scoped BigOperators
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace ExplicitAffineRelativeCollar
namespace RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
structure VectorBlockEliminationData (p : Nat) where
  Rest : Type*
  [instMeasureSpaceRest : MeasureSpace Rest]
  [instSFiniteVolumeRest : SFinite (volume : Measure Rest)]
  badInSplitCoordinates : Set (Rest × (Fin p → Real))
  measurable_bad : MeasurableSet badInSplitCoordinates
  fiber_null : ∀ rest,
    volume {u : Fin p → Real | (rest, u) ∈ badInSplitCoordinates} = 0
attribute [instance]
  VectorBlockEliminationData.instMeasureSpaceRest
  VectorBlockEliminationData.instSFiniteVolumeRest
structure MixedFaceVectorBlockCertificate
    {p N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (base : Assignment hp C)
    (κ : MixedFaceCase hp C) where
  data : VectorBlockEliminationData p
  split : MovableParameterSpace hp C → data.Rest × (Fin p → Real)
  bad_image : split '' mixedFaceBadSet hp C base κ = data.badInSplitCoordinates
  measure_transport :
    volume (mixedFaceBadSet hp C base κ) =
      ((volume : Measure data.Rest).prod volume) data.badInSplitCoordinates
end RouteB
end ExplicitAffineRelativeCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


