-- Prove2me | Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
-- name    : Carlson_TwoVariable_S_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:55:33.623509+00:00
-- url     : https://prove2.me/theorems/e8e34edf-ce24-414e-8f33-2934aca6e23b
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S/Basic.lean

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
abbrev regSIntegral (b₀ b₁ z₀ z₁ : ℂ) : ℂ :=
  regCarlsonSIntegral (pair b₀ b₁) (pair z₀ z₁)
abbrev sIntegral (b₀ b₁ z₀ z₁ : ℂ) : ℂ :=
  carlsonSIntegral (pair b₀ b₁) (pair z₀ z₁)
abbrev regSSeries (b₀ b₁ z₀ z₁ : ℂ) : ℂ :=
  regCarlsonSSeries (pair z₀ z₁) (pair b₀ b₁)
end DirichletTransform.TwoVariable


