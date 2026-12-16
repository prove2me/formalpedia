-- Prove2me | Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
-- name    : ProductObservables_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T18:03:46.635485+00:00
-- url     : https://prove2.me/theorems/c3237167-7a0c-5d63-a7bf-22c0acce29df
-- title:
--   Jordan product and commutator of observables
-- statement:
--   The Jordan product (symmetrized product) A ∘ B = (1/2)(AB + BA) and the commutator [A,B] = AB - BA of complex matrices (observables modeled as Hermitian matrices). The Jordan product is the canonical commutative product of self-adjoint operators; its non-associativity is the obstruction at the heart of the ordering ambiguity in problem #012.
-- source:
--   https://assumptionsofphysics.org/problems/012-ProductOfObservables

import Mathlib

namespace ProductObservables

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The Jordan product (symmetrized product) of two observables: A ∘ B = (AB + BA)/2. -/
noncomputable def jordanProduct (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (A * B + B * A)

/-- The commutator [A, B] = AB - BA. -/
noncomputable def commutator (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A

end ProductObservables


