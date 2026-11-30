-- Prove2me | Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:15:02.842156+00:00
-- url     : https://prove2.me/theorems/234dca37-590c-562d-9a51-667c4ce79699
-- title:
--   Endpoint Stack Affine Pullback Core
-- statement:
--   Definitions and structural lemmas for Endpoint Stack Affine Pullback Core, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean

import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Theorems.hex_b3.hex_3d.Thm_NRR_IsPrimeEquivariant_id

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace EndpointStackAffinePullbackCore
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p d n : Nat}
def parentIndex (hp : Nat.Prime p) : Fin (p - 1 + 1) → Fin (p - 1 + 1) :=
  id
def cylinderIndex (hp : Nat.Prime p) : Fin (p + 1) → Fin (p - 1 + 2) :=
  Fin.cast (by have := hp.pos; omega)
noncomputable def pullbackVertexValue
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d)
    (V : Fin (d + 1) → Fin n → Real)
    (i : Fin (d + 2)) : Fin n → Real :=
  fun c => ∑ j : Fin (d + 1), (RelativeSubdivisionCylinderCombinatorics.vertex d q i).1 j * V j c
end EndpointStackAffinePullbackCore
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


