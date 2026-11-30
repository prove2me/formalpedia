-- Prove2me | Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
-- name    : Erdos274_Arithmetic_Efficiency
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:44:53.859054+00:00
-- url     : https://prove2.me/theorems/0be7078a-ff23-5a24-844b-0389da3a85f2
-- title:
--   Efficiency
-- statement:
--   Definitions and structural lemmas for Efficiency, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/Efficiency.lean

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open Finset
noncomputable def mertensProd (Q : Finset ℕ) : ℚ := ∏ q ∈ Q, (q : ℚ) / (q - 1)
end Erdos274


