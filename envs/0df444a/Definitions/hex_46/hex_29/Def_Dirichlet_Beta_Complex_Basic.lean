-- Prove2me | Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
-- name    : Dirichlet_Beta_Complex_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:25:29.293801+00:00
-- url     : https://prove2.me/theorems/46297308-4681-40c1-958c-d6748d9aa3b5
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Fintype
@[expose] public section
noncomputable section MvBeta
namespace Complex
variable {ι : Type*} [Fintype ι]
def mvBeta (b : ι → ℂ) : ℂ :=
    (∏ i, Gamma (b i)) / Gamma (∑ i, b i)
def mvBetaConvergent : Set (ι → ℂ) :=
  {b | ∀ i, 0 < (b i).re}
end Complex
end MvBeta


