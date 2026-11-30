-- Prove2me | Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
-- name    : Erdos274_KnownCases_Solvable_ExactEight
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:08:08.940245+00:00
-- url     : https://prove2.me/theorems/9c28a0d5-5206-4658-b8c4-ec9a8ea3bd18
-- title:
--   Exact Eight
-- statement:
--   Definitions and structural lemmas for Exact Eight, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExactEight.lean

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
section Action
variable {H : Type u} [Group H] [Finite H]
end Action
section Cover
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
end Cover
end ExactEight
end Erdos274


