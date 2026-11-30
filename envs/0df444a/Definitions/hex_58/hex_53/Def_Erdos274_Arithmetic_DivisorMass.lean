-- Prove2me | Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
-- name    : Erdos274_Arithmetic_DivisorMass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:40:42.814173+00:00
-- url     : https://prove2.me/theorems/585331f6-dad7-46c2-b36b-174c429a0204
-- title:
--   Divisor Mass
-- statement:
--   Definitions and structural lemmas for Divisor Mass, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open Finset
def divisorClosure (R : Finset ℕ) : Finset ℕ := R.biUnion Nat.divisors
def mass (S : Finset ℕ) : ℕ := ∑ d ∈ S, d.totient
def divisorMass (R : Finset ℕ) : ℕ := mass (divisorClosure R)
abbrev μ : Finset ℕ → ℕ := divisorMass
variable {κ : Type*} [Fintype κ]
end Erdos274


