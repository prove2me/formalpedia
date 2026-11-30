-- Prove2me | solution 1 for Erdos274.commutator_self_eq_bot_of_minimal_normal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:50.871811+00:00
-- url     : https://prove2.me/submissions/f0f17954-0583-4e1a-9041-0e5f570aedcd

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal

set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274
namespace Erdos274
theorem _root_.solution {L : Type*} [Group L] [Group.IsSolvable L]
    {M : Subgroup L} (hMn : M.Normal) (hMne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup L, N.Normal → N ≠ ⊥ → N ≤ M → N = M) :
    ⁅M, M⁆ = ⊥ := by
  by_contra hC
  have := hMn
  exact (Group.IsSolvable.commutator_lt_of_ne_bot hMne).ne
    (hmin ⁅M, M⁆ inferInstance hC (Subgroup.commutator_le_self M))
end Erdos274
