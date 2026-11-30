-- Prove2me | Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
-- name    : Erdos274_KnownCases_Solvable_Chamber
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:07:31.11303+00:00
-- url     : https://prove2.me/theorems/0e295334-3c26-4a37-9579-3b383653e168
-- title:
--   Chamber
-- statement:
--   Definitions and structural lemmas for Chamber, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
section Coprime
variable {G : Type u} [Group G] [Finite G]
end Coprime
section Cells
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
end Cells
section Seven
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
end Seven
end Chamber
end Erdos274


