-- Prove2me | Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
-- name    : Erdos274_KnownCases_Solvable_QuotientShadow_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:24:58.327272+00:00
-- url     : https://prove2.me/theorems/b6177e9d-e4f6-539f-a019-5b277a020a69
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Theorems.hex_0c.hex_75.Thm_Subgroup_PrimeNormalChain_map

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
namespace QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open NormaliserSlice MassForm
section Shadow
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
def shadow (j : ι) : Set (G ⧸ F) := {δ | (piece C F j δ).Nonempty}
noncomputable def sz (j : ι) : ℕ := (shadow C F j).ncard
end Shadow
end QuotientShadow
namespace SevenJoin
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
variable (C : Group.ExactCovering G κ) (F : Subgroup G)
end SevenJoin
namespace QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
section Shadow
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
open Classical in
/-- The non-universal parts: `F ≰ Hⱼ`. -/
noncomputable def nonUniv : Finset ι := univ.filter fun j ↦ ¬ F ≤ C.parts j
variable [F.Normal]
def shK (j : ι) : Subgroup (G ⧸ F) :=
  (C.parts j).map ((MulAut.conj ((C.reps j : G) : G ⧸ F)).toMonoidHom.comp
    (QuotientGroup.mk' F))
end Shadow
end QuotientShadow
end Erdos274


