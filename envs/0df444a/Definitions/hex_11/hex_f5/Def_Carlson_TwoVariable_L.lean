-- Prove2me | Definitions.hex_11.hex_f5.Def_Carlson_TwoVariable_L
-- name    : Carlson_TwoVariable_L
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:09:19.443054+00:00
-- url     : https://prove2.me/theorems/11f5762e-d05c-5a20-a3e3-44793d6e7018
-- title:
--   L
-- statement:
--   Definitions and structural lemmas for L, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
abbrev regLIntegral (t b₀ b₁ x y : ℂ) : ℂ :=
  regCarlsonLIntegral t (pair b₀ b₁) (pair x y)
abbrev lIntegral (t b₀ b₁ x y : ℂ) : ℂ :=
  carlsonLIntegral t (pair b₀ b₁) (pair x y)
abbrev regLContinued (t b₀ b₁ x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) : ℂ :=
  regCarlsonLContinued t (pair x y) hz (pair b₀ b₁)
end DirichletTransform.TwoVariable
end


