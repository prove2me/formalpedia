-- Prove2me | Definitions.hex_10.hex_89.Def_Carlson_L_Series
-- name    : Carlson_L_Series
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:35:13.997289+00:00
-- url     : https://prove2.me/theorems/1089fbb2-7ada-55a6-8cb1-0120c2050b00
-- title:
--   Series
-- statement:
--   Definitions and structural lemmas for Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonLCoeff (n : ℕ) (t : ℂ) : ℂ :=
  iteratedDeriv n (carlsonLKernel t) 1 / n.factorial
end DirichletTransform
end


