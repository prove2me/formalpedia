-- Prove2me | Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
-- name    : SeveralComplexVariables_PolynomialDerivatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:31:01.247586+00:00
-- url     : https://prove2.me/theorems/21c6f3b4-55d0-4bd9-b6f6-234cc1162656
-- title:
--   Polynomial Derivatives
-- statement:
--   Definitions and structural lemmas for Polynomial Derivatives, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolynomialDerivatives.lean

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Polynomial
set_option autoImplicit true
@[expose] public section
open scoped Classical
@[expose] public section
noncomputable section
namespace MvPolynomial
variable {ι : Type*}
end MvPolynomial


