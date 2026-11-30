-- Prove2me | Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
-- name    : Carlson_R_Integral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:48.380712+00:00
-- url     : https://prove2.me/theorems/9b60ec7f-2310-430d-a9d9-81b81e3a6103
-- title:
--   Integral
-- statement:
--   Definitions and structural lemmas for Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Integral.lean

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonR


