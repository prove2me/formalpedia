-- Prove2me | Definitions.hex_b3.hex_39.Def_Erdos274_Statements
-- name    : Erdos274_Statements
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:24:22.225609+00:00
-- url     : https://prove2.me/theorems/b3397d0e-5dda-50de-bdaf-eb207aed510a
-- title:
--   Statements
-- statement:
--   Definitions and structural lemmas for Statements, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Statements.lean

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.GroupTheory.Index
set_option autoImplicit true
@[expose] public section
@[expose] public section
universe u v
namespace Erdos274
def GroupSatisfiesHerzogSchonheim (G : Type u) [Group G] : Prop :=
  ∀ (ι : Type v) [Fintype ι], ∀ (P : Group.ExactCovering G ι),
    1 < Fintype.card ι →
      ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index
def AllFiniteGroupsBelowSatisfyHerzogSchonheim (n : ℕ) : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q],
    Nat.card Q < n → GroupSatisfiesHerzogSchonheim.{u, v} Q
end Erdos274


