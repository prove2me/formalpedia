-- Prove2me | Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
-- name    : ColomboGeneralK2_OddSlidingRootBasis
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:32:39.672597+00:00
-- url     : https://prove2.me/theorems/b9e35782-750f-4cf6-bf85-a1f331fa8b18
-- title:
--   Odd Sliding Root Basis
-- statement:
--   Definitions and structural lemmas for Odd Sliding Root Basis, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean

import Mathlib.LinearAlgebra.Vandermonde
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
namespace ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
def slidingRoot (q : ℕ) (A B : ℕ → R) (v : Fin q) : R[X] :=
  (∏ h ∈ range (v : ℕ), (X - C (B h))) *
    (∏ h ∈ Ico ((v : ℕ) + 1) q, (X - C (A h)))
def crossGapProduct (q : ℕ) (A B : ℕ → R) : R :=
  ∏ i ∈ range q, ∏ j ∈ Ico (i + 1) q, (B i - A j)
def coefficientMatrix (q : ℕ) (A B : ℕ → R) : Matrix (Fin q) (Fin q) R :=
  .of fun i v ↦ (slidingRoot q A B v).coeff i
def evalMatrix (q : ℕ) (A B : ℕ → R) (y : Fin q → R) : Matrix (Fin q) (Fin q) R :=
  .of fun v j ↦ (slidingRoot q A B v).eval (y j)
section Ordered
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
end Ordered
end
end ColomboGeneralK2.OddSlidingRootBasis


