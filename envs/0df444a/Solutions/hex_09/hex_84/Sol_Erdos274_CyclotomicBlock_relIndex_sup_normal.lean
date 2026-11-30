-- Prove2me | solution 1 for Erdos274.CyclotomicBlock.relIndex_sup_normal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:54.74184+00:00
-- url     : https://prove2.me/submissions/195547bb-560b-4ed5-a411-6ec704b146ee

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]
namespace Erdos274.CyclotomicBlock
theorem _root_.solution [Finite H] (M V : Subgroup H) [V.Normal] :
    M.relIndex (M ⊔ V) = (M ⊓ V).relIndex V := by
  have h1 := Subgroup.relIndex_mul_relIndex (M ⊓ V) M (M ⊔ V) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (M ⊓ V) V (M ⊔ V) inf_le_right le_sup_right
  have h3 : V.relIndex (M ⊔ V) = (M ⊓ V).relIndex M := by
    rw [Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right V M, inf_comm]
  rw [h3, ← h1, mul_comm] at h2
  have h0 : (M ⊓ V).relIndex M ≠ 0 := ((M ⊓ V).subgroupOf M).index_ne_zero_of_finite
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) h2).symm
end Erdos274.CyclotomicBlock
