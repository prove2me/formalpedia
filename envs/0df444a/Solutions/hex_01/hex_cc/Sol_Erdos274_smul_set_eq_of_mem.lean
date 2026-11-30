-- Prove2me | solution 1 for Erdos274.smul_set_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:00.934682+00:00
-- url     : https://prove2.me/submissions/ce34dec2-2147-46ba-833a-8c9af6f20f4d

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]
namespace Erdos274
theorem _root_.solution {a y : G} {L : Subgroup G}
    (hy : y ∈ a • (L : Set G)) : a • (L : Set G) = y • (L : Set G) :=
  (leftCoset_eq_iff L).mpr ((mem_leftCoset_iff a).mp hy)
end Erdos274
