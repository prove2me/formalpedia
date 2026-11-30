-- Prove2me | Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
-- name    : Erdos274_KnownCases_Solvable_HallRestriction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:06:39.868405+00:00
-- url     : https://prove2.me/theorems/264f4c7f-cd38-56d1-9de6-3de69e5cdbe8
-- title:
--   Hall Restriction
-- statement:
--   Definitions and structural lemmas for Hall Restriction, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
set_option autoImplicit true
@[expose] public section
@[expose] public section
universe u v
namespace Erdos274
namespace HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
section Index
end Index
section Cosets
variable [Finite G]
end Cosets
section Restriction
variable {ι : Type v} [Fintype ι]
end Restriction
end HallRestriction
end Erdos274


