-- Prove2me | Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
-- name    : Carlson_TwoVariable_Quadratic_Polynomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:57:59.22634+00:00
-- url     : https://prove2.me/theorems/4bb48dda-abd5-47f3-921b-27a9e17dc356
-- title:
--   Polynomial
-- statement:
--   Definitions and structural lemmas for Polynomial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean

module
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


