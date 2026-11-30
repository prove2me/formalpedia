-- Prove2me | Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
-- name    : Pochhammer_Gamma
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:03:57.425575+00:00
-- url     : https://prove2.me/theorems/39d6af86-61ba-470b-8193-e5c3e732c486
-- title:
--   Gamma
-- statement:
--   Definitions and structural lemmas for Gamma, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
@[expose] section
noncomputable section
namespace Complex
end Complex
namespace Real
end Real
end
end
open Complex
@[expose] public section
noncomputable section
namespace DirichletTransform
def IsCarlsonGammaRegular (w : ℂ) : Prop :=
  ∀ n : ℕ, w ≠ -(n : ℂ)
end DirichletTransform


