-- Prove2me | Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
-- name    : Carlson_TwoVariable_T
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:06.048018+00:00
-- url     : https://prove2.me/theorems/89c4a930-39d7-54c8-8564-f6fa662627a9
-- title:
--   T
-- statement:
--   Definitions and structural lemmas for T, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonTwoVariable
namespace DirichletTransform.TwoVariable
abbrev regTIntegral (b₀ b₁ x y : ℂ) : ℂ :=
  regCarlsonTIntegral (pair b₀ b₁) (pair x y)
abbrev tIntegral (b₀ b₁ x y : ℂ) : ℂ :=
  carlsonTIntegral (pair b₀ b₁) (pair x y)
def TVariableDomain (x y : ℂ) : Prop :=
  pair x y ∈ carlsonTVariableDomain
def IsRegTContinuation (x y : ℂ) (G : (Fin 2 → ℂ) → ℂ) : Prop :=
  IsRegCarlsonTContinuation (pair x y) G
end DirichletTransform.TwoVariable
end CarlsonTwoVariable


