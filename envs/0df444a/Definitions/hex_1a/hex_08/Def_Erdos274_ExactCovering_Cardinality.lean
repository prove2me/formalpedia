-- Prove2me | Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
-- name    : Erdos274_ExactCovering_Cardinality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:05:40.028791+00:00
-- url     : https://prove2.me/theorems/1a089b29-d6ad-499a-be1d-f58f207e8ee7
-- title:
--   Cardinality
-- statement:
--   Definitions and structural lemmas for Cardinality, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
set_option autoImplicit true
@[expose] public section
@[expose] public section
universe u v
open scoped BigOperators Cardinal Pointwise
namespace Erdos274
section CardinalSemantics
variable {α β : Type u}
end CardinalSemantics
section QuotientCardinality
variable {G Q : Type u} [Group G] [Group Q]
variable {ι : Type v} [Fintype ι]
end QuotientCardinality
section CoverNontrivial
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
end CoverNontrivial
section InfiniteGroups
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]
end InfiniteGroups
end Erdos274


