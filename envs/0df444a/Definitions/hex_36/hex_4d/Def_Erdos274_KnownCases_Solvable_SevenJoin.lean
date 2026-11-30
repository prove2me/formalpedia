-- Prove2me | Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
-- name    : Erdos274_KnownCases_Solvable_SevenJoin
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:38:38.555239+00:00
-- url     : https://prove2.me/theorems/364dd021-2628-4ab2-a13a-4ca4f5274f34
-- title:
--   Seven Join
-- statement:
--   Definitions and structural lemmas for Seven Join, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenJoin.lean

module
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Tactic.NormNum.Prime
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
namespace SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
section Minimals
variable {ι : Type*}
open Classical in
/-- The minimal elements of a finite set of vectors. -/
noncomputable def minimals (S : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  S.filter fun x ↦ ∀ y ∈ S, y ≤ x → y = x
end Minimals
section Join
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
end Join
end SevenJoin
end Erdos274


