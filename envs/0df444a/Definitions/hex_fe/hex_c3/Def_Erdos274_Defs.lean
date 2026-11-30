-- Prove2me | Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
-- name    : Erdos274_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:40:38.228743+00:00
-- url     : https://prove2.me/theorems/fec3f392-58b3-545a-a11b-01b38a2b9e61
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Defs.lean

module
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Pointwise
namespace Erdos274
structure Group.ExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  /-- The subgroups whose cosets form the partition. -/
  parts : ι → Subgroup G
  /-- A representative for each coset. -/
  reps : ι → G
  /-- Each part is nonempty (automatic for a subgroup; present upstream). -/
  nonempty (i : ι) : (parts i : Set G).Nonempty
  disjoint : (Set.univ (α := ι)).PairwiseDisjoint fun i ↦ reps i • (parts i : Set G)
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ
namespace Group.ExactCovering
variable {G ι : Type*} [Group G] [Fintype ι] (P : Group.ExactCovering G ι)
end Group.ExactCovering
end Erdos274


