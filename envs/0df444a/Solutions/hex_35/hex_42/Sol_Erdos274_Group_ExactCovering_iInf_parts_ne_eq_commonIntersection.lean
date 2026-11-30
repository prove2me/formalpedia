-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.iInf_parts_ne_eq_commonIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:06.623042+00:00
-- url     : https://prove2.me/submissions/cffcd584-b1fc-451a-a318-57da8a639990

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
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Theorems.hex_3a.hex_66.Thm_Erdos274_Group_ExactCovering_commonIntersection_le_part
public import Theorems.hex_0c.hex_1d.Thm_Erdos274_Group_ExactCovering_subgroup_le_part_of_le_other_parts

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution (k : ι) :
    (⨅ i : {i // i ≠ k}, P.parts i.1) = P.commonIntersection := by
  have hk : (⨅ i : {i // i ≠ k}, P.parts i.1) ≤ P.parts k := by
    apply P.subgroup_le_part_of_le_other_parts
    intro i hik
    exact iInf_le_of_le ⟨i, hik⟩ le_rfl
  apply le_antisymm
  · apply le_iInf
    intro i
    by_cases hik : i = k
    · simpa only [hik] using hk
    · exact iInf_le_of_le ⟨i, hik⟩ le_rfl
  · apply le_iInf
    intro i
    exact P.commonIntersection_le_part i.1
end Erdos274.Group.ExactCovering
