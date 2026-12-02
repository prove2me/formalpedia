-- Prove2me | Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
-- name    : MarshallHall_PartialAction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T07:53:40.425813+00:00
-- url     : https://prove2.me/theorems/617cda3e-e894-58e0-acf3-9f2e9eef71b7
-- title:
--   Partial Action
-- statement:
--   Definitions and structural lemmas for Partial Action, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/PartialAction.lean

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Fintype
set_option autoImplicit true
open Function
noncomputable section
namespace MarshallHall
universe u
variable {G : Type u} [Group G]
abbrev RightCosetQuotient (H : Subgroup G) :=
  Quotient (QuotientGroup.rightRel H)
abbrev LeftCosetQuotient (H : Subgroup G) :=
  Quotient (QuotientGroup.leftRel H)
def leftMul (H : Subgroup G) (a : G) : LeftCosetQuotient H → LeftCosetQuotient H :=
  Quotient.lift (fun x : G => Quotient.mk'' (a * x)) (by
    intro x y hxy
    apply Quotient.sound'
    have hxy' : (QuotientGroup.leftRel H) x y := hxy
    rw [QuotientGroup.leftRel_apply] at hxy' ⊢
    simpa [mul_assoc] using hxy')
@[simp]
theorem leftMul_mk (H : Subgroup G) (a x : G) :
    leftMul H a (Quotient.mk'' x) = Quotient.mk'' (a * x) := rfl
def leftMulEquiv (H : Subgroup G) (a : G) :
    LeftCosetQuotient H ≃ LeftCosetQuotient H where
  toFun := leftMul H a
  invFun := leftMul H a⁻¹
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [leftMul]
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [leftMul]
@[simp]
theorem leftMulEquiv_mk (H : Subgroup G) (a x : G) :
    leftMulEquiv H a (Quotient.mk'' x) = Quotient.mk'' (a * x) := rfl
@[simp]
theorem leftMulEquiv_one (H : Subgroup G) (x : LeftCosetQuotient H) :
    leftMulEquiv H 1 x = x := by
  refine Quotient.inductionOn x ?_
  intro x
  simp [leftMulEquiv, leftMul]
section Restricted
variable {Q : Type u} (A : Set Q) (e : Q ≃ Q)
def restrictedEquiv :
    {x : A // e x.1 ∈ A} ≃
      {y : A // ∃ x : A, e x.1 ∈ A ∧ e x.1 = y.1} where
  toFun x := ⟨⟨e x.1, x.2⟩, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    rw [← hxy, e.symm_apply_apply]
    exact x.2⟩, by
      rw [e.apply_symm_apply]
      exact y.1.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    simp
@[simp]
theorem restrictedEquiv_apply (x : {x : A // e x.1 ∈ A}) :
    restrictedEquiv A e x =
      ⟨⟨e x.1, x.2⟩, ⟨x.1, x.2, rfl⟩⟩ := rfl
end Restricted
def rightMul (H : Subgroup G) (a : G) : RightCosetQuotient H → RightCosetQuotient H :=
  Quotient.lift (fun x : G => Quotient.mk'' (x * a)) (by
    intro x y hxy
    apply Quotient.sound'
    have hxy' : (QuotientGroup.rightRel H) x y := hxy
    rw [QuotientGroup.rightRel_apply] at hxy' ⊢
    simpa [mul_assoc] using hxy')
@[simp]
theorem rightMul_mk (H : Subgroup G) (a x : G) :
    rightMul H a (Quotient.mk'' x) = Quotient.mk'' (x * a) := rfl
def rightMulEquiv (H : Subgroup G) (a : G) :
    RightCosetQuotient H ≃ RightCosetQuotient H where
  toFun := rightMul H a
  invFun := rightMul H a⁻¹
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [rightMul]
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    simp [rightMul]
end MarshallHall


