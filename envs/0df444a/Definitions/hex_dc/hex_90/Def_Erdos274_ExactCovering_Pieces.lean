-- Prove2me | Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
-- name    : Erdos274_ExactCovering_Pieces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:49:37.481221+00:00
-- url     : https://prove2.me/theorems/dc9007c7-a79e-49cb-ad9c-c10ed162e814
-- title:
--   Pieces
-- statement:
--   Definitions and structural lemmas for Pieces, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open Finset
open scoped Pointwise
universe u v
namespace NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
section Pieces
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)
open Classical in
/-- The part `i` restricted to the left `N`-coset `δ`. -/
noncomputable def piece (i : ι) (δ : G ⧸ N) : Finset G :=
  univ.filter fun x ↦ x ∈ C.reps i • (C.parts i : Set G) ∧ (x : G ⧸ N) = δ
end Pieces
end NormaliserSlice
end Erdos274


