-- Prove2me | Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
-- name    : Erdos274_KnownCases_Solvable_CyclotomicBlock
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:49:59.455556+00:00
-- url     : https://prove2.me/theorems/b07d0463-37b6-57ce-8259-d567b86156d1
-- title:
--   Cyclotomic Block
-- statement:
--   Definitions and structural lemmas for Cyclotomic Block, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]
def IsPResidual (p : ℕ) (H : Type*) [Group H] : Prop :=
  ∀ N : Subgroup H, N.Normal → ¬ p ∣ N.index → N = ⊤
section Core
variable [Finite H]
end Core
end CyclotomicBlock
end Erdos274


