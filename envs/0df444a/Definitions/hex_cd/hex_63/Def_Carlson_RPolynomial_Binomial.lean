-- Prove2me | Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
-- name    : Carlson_RPolynomial_Binomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:06.902287+00:00
-- url     : https://prove2.me/theorems/cd639e51-e969-4b4a-a07f-b6352507823e
-- title:
--   Binomial
-- statement:
--   Definitions and structural lemmas for Binomial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Binomial.lean

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonRPolynomial


