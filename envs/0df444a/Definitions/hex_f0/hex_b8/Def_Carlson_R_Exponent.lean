-- Prove2me | Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
-- name    : Carlson_R_Exponent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:16:46.677245+00:00
-- url     : https://prove2.me/theorems/f0b8b99f-9873-5cf7-a700-b2dca1ba981d
-- title:
--   Exponent
-- statement:
--   Definitions and structural lemmas for Exponent, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


