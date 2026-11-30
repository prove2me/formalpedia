-- Prove2me | Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:25:07.055452+00:00
-- url     : https://prove2.me/theorems/7f39c535-ff83-507f-a477-1f6041860ae7
-- title:
--   Stable Collar Existence Audit
-- statement:
--   Definitions and structural lemmas for Stable Collar Existence Audit, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarExistenceAudit.lean

import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace NRR
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EndpointFaceRefinement
open RelativeCollarMiddlePrismEndpointsCore
open SubdivisionPrismCharts
variable {p : Nat}
def DeviationSkeletonFree
    (hp : Nat.Prime p) (N : Nat) (F : ContinuousCoordinateMap p) : Prop :=
  ∀ (q : TopCell hp N) (w : StandardSimplex (p - 1)),
    (∀ r : Fin (p - 1),
      value hp N F q w (ReferenceAffineOrbitCount.coordinateLabel hp r) =
        value hp N F q w (ReferenceAffineOrbitCount.lastLabel hp)) →
    StandardSimplex.IsInterior w
namespace StableCollar
end StableCollar
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


