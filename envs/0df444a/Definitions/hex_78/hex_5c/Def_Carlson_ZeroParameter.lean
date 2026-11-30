-- Prove2me | Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
-- name    : Carlson_ZeroParameter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:20:58.815829+00:00
-- url     : https://prove2.me/theorems/785ca6bd-d353-56aa-9844-11b8ac53b32b
-- title:
--   Zero Parameter
-- statement:
--   Definitions and structural lemmas for Zero Parameter, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


