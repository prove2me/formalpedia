-- Prove2me | Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
-- name    : Carlson_RPolynomial_Differential
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:39.747654+00:00
-- url     : https://prove2.me/theorems/c1ae8fbc-24a2-4bc6-8a92-e56578257e50
-- title:
--   Differential
-- statement:
--   Definitions and structural lemmas for Differential, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


