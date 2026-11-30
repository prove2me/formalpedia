-- Prove2me | Definitions.hex_58.hex_9f.Def_Carlson_TwoVariable_Quadratic_Integral
-- name    : Carlson_TwoVariable_Quadratic_Integral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:47:18.268561+00:00
-- url     : https://prove2.me/theorems/589f5ed0-da55-5e24-8f5d-615821d5970a
-- title:
--   Integral
-- statement:
--   Definitions and structural lemmas for Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Integral.lean

module
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


