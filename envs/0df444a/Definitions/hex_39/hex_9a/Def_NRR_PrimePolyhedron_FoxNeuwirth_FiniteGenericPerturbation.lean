-- Prove2me | Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:11:17.281748+00:00
-- url     : https://prove2.me/theorems/399ab46a-88fb-5c8b-a0db-93213be73b4b
-- title:
--   Finite Generic Perturbation
-- statement:
--   Definitions and structural lemmas for Finite Generic Perturbation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean

import Mathlib
set_option autoImplicit true
namespace NRR
namespace FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
noncomputable def matrixPath (A B : Matrix n n Real) : Matrix n n Real[X] :=
  Matrix.of fun i j => C (A i j) + X * C (B i j - A i j)
noncomputable def determinantPath (A B : Matrix n n Real) : Real[X] :=
  Matrix.det (matrixPath A B)
end FiniteGenericPerturbation
end NRR


