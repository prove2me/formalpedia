-- Prove2me | Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
-- name    : Erdos274_ExactCovering_FiniteIndex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:44:55.751729+00:00
-- url     : https://prove2.me/theorems/a45bae03-8ccc-4e3f-a219-0ce5c81559d0
-- title:
--   Finite Index
-- statement:
--   Definitions and structural lemmas for Finite Index, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/FiniteIndex.lean

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Linarith
set_option autoImplicit true
@[expose] public section
@[expose] public section
universe u v
open scoped Cardinal Pointwise
namespace Erdos274
section ExactCovering
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
namespace Group.ExactCovering
variable (P : Group.ExactCovering G ι)
def commonIntersection : Subgroup G :=
  ⨅ i, P.parts i
def partsSup : Subgroup G :=
  ⨆ i, P.parts i
def commonCore : Subgroup G :=
  P.commonIntersection.normalCore
instance commonCore_normal : P.commonCore.Normal := by
  change P.commonIntersection.normalCore.Normal
  exact Subgroup.normalCore_normal _
end Group.ExactCovering
end ExactCovering
end Erdos274


