-- Prove2me | Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
-- name    : Pochhammer_Vandermonde
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:51:53.821598+00:00
-- url     : https://prove2.me/theorems/8bfec67b-a1b0-417c-b9bf-d20acca42889
-- title:
--   Vandermonde
-- statement:
--   Definitions and structural lemmas for Vandermonde, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Vandermonde.lean

module
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
@[expose] section
noncomputable section
variable {R : Type*}
end


