-- Prove2me | Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
-- name    : Erdos274_FiniteGroup_PrimaryPart
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:46:41.094813+00:00
-- url     : https://prove2.me/theorems/0533600f-294c-4c79-b26b-7af9e15b9009
-- title:
--   Primary Part
-- statement:
--   Definitions and structural lemmas for Primary Part, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
section CosetHelpers
section
variable {G' : Type*} [Group G']
end
end CosetHelpers
end Erdos274


