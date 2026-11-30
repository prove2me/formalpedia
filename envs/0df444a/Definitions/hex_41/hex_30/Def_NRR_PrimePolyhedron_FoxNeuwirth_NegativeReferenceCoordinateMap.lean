-- Prove2me | Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:10:52.236162+00:00
-- url     : https://prove2.me/theorems/41307220-79ed-559a-be30-ae36162fd9c9
-- title:
--   Negative Reference Coordinate Map
-- statement:
--   Definitions and structural lemmas for Negative Reference Coordinate Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean

import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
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
open FoxNeuwirthOrderComplex
variable {p : Nat}
noncomputable def negativeReferenceCoordinateMap
    (hp : Nat.Prime p) : CoordinateAffineVertexMap p where
  vertexValue c i :=
    (referenceCoordinateMap hp).vertexValue c i - referenceCoordinateAbsBound hp
end AAK
end NRR


