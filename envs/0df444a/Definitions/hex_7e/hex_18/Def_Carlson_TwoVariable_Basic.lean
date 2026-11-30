-- Prove2me | Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
-- name    : Carlson_TwoVariable_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:04:20.163474+00:00
-- url     : https://prove2.me/theorems/7e18fbe7-de69-5081-a35a-23ef35bbb924
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Basic.lean

module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical Matrix
@[expose] public section
noncomputable section CarlsonTwoVariable
namespace DirichletTransform.TwoVariable
def pair (x y : ℂ) : Fin 2 → ℂ := ![x, y]
def swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
end DirichletTransform.TwoVariable
end CarlsonTwoVariable


