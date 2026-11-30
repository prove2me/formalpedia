-- Prove2me | Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:12:08.507553+00:00
-- url     : https://prove2.me/theorems/a93d51dd-83d9-4466-b854-a6e5916473b7
-- title:
--   Affine Subdivision Determinant
-- statement:
--   Definitions and structural lemmas for Affine Subdivision Determinant, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
set_option autoImplicit true
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace NRR
namespace AffineSubdivisionDeterminant
set_option linter.deprecated false
noncomputable def stepVertexMatrix
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Real :=
  fun r k => (prefixBarycenter n pi k).val r
noncomputable def prefixAverageMatrix (n : Nat) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Real :=
  fun r k => if r.1 ≤ k.1 then (k.1 + 1 : Real)⁻¹ else 0
noncomputable def iterVertexMatrix
    (n N : Nat) (rho : Fin N → Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Real :=
  fun r k => (affineCompMap n N rho (stdSimplex.vertex (S := Real) k)).val r
end AffineSubdivisionDeterminant
end NRR


