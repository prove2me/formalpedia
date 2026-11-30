-- Prove2me | Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
-- name    : Carlson_RPolynomial_SharpEstimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:50:19.391914+00:00
-- url     : https://prove2.me/theorems/e4a2b2aa-8334-4c97-8328-4e874b9d1ba8
-- title:
--   Sharp Estimates
-- statement:
--   Definitions and structural lemmas for Sharp Estimates, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


