-- Prove2me | Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:31:00.982539+00:00
-- url     : https://prove2.me/theorems/08d83396-b35f-4b46-b4fc-e5f674749361
-- title:
--   Finite Multivariate Generic Perturbation
-- statement:
--   Definitions and structural lemmas for Finite Multivariate Generic Perturbation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
set_option autoImplicit true
namespace NRR
namespace FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
noncomputable def linePolynomial
    (a b : J → Real) (P : MvPolynomial J Real) : Real[X] :=
  MvPolynomial.eval₂ Polynomial.C
    (fun j => Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j - a j)) P
end FiniteMultivariateGenericPerturbation
end NRR


