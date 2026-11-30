-- Prove2me | Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:09:50.77615+00:00
-- url     : https://prove2.me/theorems/3a61c64d-f30d-5b5f-878a-02d8854976d3
-- title:
--   Reference Subdivision Regular
-- statement:
--   Definitions and structural lemmas for Reference Subdivision Regular, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
set_option autoImplicit true
namespace NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace FoxNeuwirthOrderComplex
namespace RefinedAffineMap
variable {p : Nat}
noncomputable def originalAugmentedMatrix
    (hp : Nat.Prime p) (F : CoordinateAffineVertexMap p)
    (s : Simplex p (p - 1)) : Matrix (Fin (p - 1 + 1)) (Fin (p - 1 + 1)) Real :=
  (F.deviation hp).augmentedMatrix s
end RefinedAffineMap
end FoxNeuwirthOrderComplex
end NRR


