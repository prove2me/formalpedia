-- Prove2me | Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
-- name    : Erdos274_KnownCases_Solvable_SevenCB
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:08:41.924075+00:00
-- url     : https://prove2.me/theorems/d1bc8fd4-53ca-4d31-aedb-f7cb666dc559
-- title:
--   Seven CB
-- statement:
--   Definitions and structural lemmas for Seven CB, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenCB.lean

module
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace SevenCB
open QuotientShadow SevenJoin Chamber CyclotomicBlock ExactEight
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
end SevenCB
end Erdos274


