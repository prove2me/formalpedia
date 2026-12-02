-- Prove2me | solution 1 for MarshallHall.leftMulEquiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:09.877835+00:00
-- url     : https://prove2.me/submissions/5b49cbeb-0db1-4b66-b184-19356bf6f5a5

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Fintype
import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Group G]
namespace MarshallHall
theorem _root_.solution (H : Subgroup G) (a b : G)
    (x : LeftCosetQuotient H) :
    leftMulEquiv H (a * b) x =
      leftMulEquiv H a (leftMulEquiv H b x) := by
  refine Quotient.inductionOn x ?_
  intro x
  simp [leftMulEquiv, leftMul, mul_assoc]
end MarshallHall
