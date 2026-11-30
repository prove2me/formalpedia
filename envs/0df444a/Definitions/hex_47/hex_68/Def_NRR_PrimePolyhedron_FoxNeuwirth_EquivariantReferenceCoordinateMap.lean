-- Prove2me | Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:03:53.827402+00:00
-- url     : https://prove2.me/theorems/4768674e-1c4a-5118-a1cf-d3a695641fbb
-- title:
--   Equivariant Reference Coordinate Map
-- statement:
--   Definitions and structural lemmas for Equivariant Reference Coordinate Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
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
noncomputable def equivariantReferenceCoordinateMap
    (hp : Nat.Prime p) : CoordinateAffineVertexMap p where
  vertexValue c i :=
    if c.IsTop then
      -ReferenceAffineOrbitCount.epsilon hp *
        (ReferenceAffineOrbitCount.triangular (c.rank i).1 : Real)
    else
      (c.blockIndex i : Real)
noncomputable def equivariantReferenceAbsBound (hp : Nat.Prime p) : Real :=
  1 + ∑ c : BarredPermutation p,
    ∑ i : Fin p, |(equivariantReferenceCoordinateMap hp).vertexValue c i|
noncomputable def positiveEquivariantReferenceCoordinateMap
    (hp : Nat.Prime p) : CoordinateAffineVertexMap p where
  vertexValue c i :=
    (equivariantReferenceCoordinateMap hp).vertexValue c i +
      equivariantReferenceAbsBound hp
noncomputable def negativeEquivariantReferenceCoordinateMap
    (hp : Nat.Prime p) : CoordinateAffineVertexMap p where
  vertexValue c i :=
    (equivariantReferenceCoordinateMap hp).vertexValue c i -
      equivariantReferenceAbsBound hp
end AAK
end NRR


