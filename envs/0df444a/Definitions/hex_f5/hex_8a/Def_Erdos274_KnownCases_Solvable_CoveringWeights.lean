-- Prove2me | Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
-- name    : Erdos274_KnownCases_Solvable_CoveringWeights
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:32:03.89546+00:00
-- url     : https://prove2.me/theorems/f58a534a-0ac6-5bbd-b186-fccbc5a06165
-- title:
--   Covering Weights
-- statement:
--   Definitions and structural lemmas for Covering Weights, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
section Covering
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
noncomputable def loc (j : κ) : ℕ := (C.parts j).relIndex F
noncomputable def head (j : κ) : ℕ := F.index / sz C F j
variable [F.Normal]
end Covering
section ExponentData
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
end ExponentData
end SevenJoin
end Erdos274


