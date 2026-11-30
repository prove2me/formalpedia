-- Prove2me | Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
-- name    : Carlson_TwoVariable_PolynomialDifferential
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:56:55.490249+00:00
-- url     : https://prove2.me/theorems/54f5751c-f8a8-5ade-958d-8a88d7abe3eb
-- title:
--   Polynomial Differential
-- statement:
--   Definitions and structural lemmas for Polynomial Differential, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Complex Polynomial Finset
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable
end


