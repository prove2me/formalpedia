-- Prove2me | Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
-- name    : Carlson_TwoVariable_Quadratic_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:46:49.099981+00:00
-- url     : https://prove2.me/theorems/d00ee551-030f-59c0-b60b-5bd368b23dfc
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Geometry.lean

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
def arithmeticMeanSq (x y : ℂ) : ℂ := ((x + y) / 2) ^ 2
def geometricMeanSq (x y : ℂ) : ℂ := x * y
def FirstQuadraticDomain (x y : ℂ) : Prop :=
  pair x y ∈ carlsonRVariableDomain ∧
    pair (arithmeticMeanSq x y) (geometricMeanSq x y) ∈ carlsonRVariableDomain
def SecondQuadraticDomain (x y : ℂ) : Prop :=
  pair (x ^ 2) (y ^ 2) ∈ carlsonRVariableDomain ∧
    pair (arithmeticMeanSq x y) (geometricMeanSq x y) ∈ carlsonRVariableDomain
end DirichletTransform.TwoVariable


