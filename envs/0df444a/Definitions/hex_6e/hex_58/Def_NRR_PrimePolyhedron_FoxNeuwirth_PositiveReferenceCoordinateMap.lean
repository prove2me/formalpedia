-- Prove2me | Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:10:13.750274+00:00
-- url     : https://prove2.me/theorems/6e58725a-3094-5f1e-b023-b5f90009f39a
-- title:
--   Positive Reference Coordinate Map
-- statement:
--   Definitions and structural lemmas for Positive Reference Coordinate Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean

import Definitions.hex_08.hex_19.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceCoordinateLift
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
namespace AAK
open scoped BigOperators
open FoxNeuwirthOrderComplex
variable {p : Nat}
noncomputable def referenceCoordinateAbsBound (hp : Nat.Prime p) : Real :=
  1 + ∑ c : BarredPermutation p, ∑ i : Fin p, |(referenceCoordinateMap hp).vertexValue c i|
noncomputable def positiveReferenceCoordinateMap
    (hp : Nat.Prime p) : CoordinateAffineVertexMap p where
  vertexValue c i :=
    (referenceCoordinateMap hp).vertexValue c i + referenceCoordinateAbsBound hp
end AAK
end NRR


