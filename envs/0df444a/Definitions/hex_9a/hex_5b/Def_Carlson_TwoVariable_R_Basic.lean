-- Prove2me | Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
-- name    : Carlson_TwoVariable_R_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:03.984258+00:00
-- url     : https://prove2.me/theorems/9a5b8dc9-dc66-422f-9ef2-d32b49af543a
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Basic.lean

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
abbrev regRIntegral (t b₀ b₁ z₀ z₁ : ℂ) : ℂ :=
  regCarlsonRIntegral t (pair b₀ b₁) (pair z₀ z₁)
abbrev rIntegral (t b₀ b₁ z₀ z₁ : ℂ) : ℂ :=
  carlsonRIntegral t (pair b₀ b₁) (pair z₀ z₁)
end DirichletTransform.TwoVariable


