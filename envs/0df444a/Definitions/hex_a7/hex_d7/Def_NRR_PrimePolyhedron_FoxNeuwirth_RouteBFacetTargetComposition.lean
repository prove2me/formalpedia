-- Prove2me | Definitions.hex_a7.hex_d7.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:58:47.873673+00:00
-- url     : https://prove2.me/theorems/a7d7a9a3-589a-5644-801e-cfff50911e05
-- title:
--   Route BFacet Target Composition
-- statement:
--   Definitions and structural lemmas for Route BFacet Target Composition, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetTargetComposition.lean

import Definitions.hex_f3.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBEndpointFacetTargets
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace RouteBFacetTargetComposition
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ReferenceAffineOrbitCount
open ExplicitAffineRelativeCollar.RouteB
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentReverse
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericityNonzero
open RouteBEndpointFacetTargets
open ExplicitAffineRelativeCollar.RouteB
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
def UpperFacetTargets
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (k : Fin (p + 1)),
    ∃ target : Fin (p + 1) → Fin p → Real,
      (∀ i j, (C.vertex q i).time.1 = 1 →
        target i j = (localVertexMap hp C a q).value i j) ∧
      facetDeterminant hp (⟨target⟩ : VertexMap p) k ≠ 0
def FrozenFacetTargets
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C) : Prop :=
  ∀ (q : C.Cell) (k : Fin (p + 1)),
    ∃ target : Fin (p + 1) → Fin p → Real,
      LocalTargetRespectsFrozen hp C a q target ∧
      facetDeterminant hp (⟨target⟩ : VertexMap p) k ≠ 0
end RouteBFacetTargetComposition
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


