-- Prove2me | Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
-- name    : Erdos274_KnownCases_Solvable_Minimality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:05:50.949131+00:00
-- url     : https://prove2.me/theorems/a14608a6-6d75-4ffe-bdec-6b6345d0249f
-- title:
--   Minimality
-- statement:
--   Definitions and structural lemmas for Minimality, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Minimality.lean

module
public import Definitions.hex_b3.hex_39.Def_Erdos274_Statements
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Finite
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
universe u v
def AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim
    (n : ℕ) : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q] [Group.IsSolvable Q],
    Nat.card Q < n → GroupSatisfiesHerzogSchonheim.{u, v} Q
def Group.ExactCovering.HasProperCounterexampleSubpartition
    {G : Type u} [Group G] {ι : Type v} [Fintype ι]
    (P : Group.ExactCovering G ι) : Prop :=
  ∃ (K : Subgroup G) (κ : Type v) (_ : Fintype κ)
      (Q : Group.ExactCovering K κ) (e : κ ↪ ι),
    K < ⊤ ∧
    1 < Fintype.card κ ∧
    ∀ j : κ,
      (P.parts (e j)).index = K.index * (Q.parts j).index
namespace Group.ExactCovering
variable {G : Type u} [Group G] [Finite G]
variable {ι : Type v} [Fintype ι]
variable [Group.IsSolvable G]
end Group.ExactCovering
end Erdos274


