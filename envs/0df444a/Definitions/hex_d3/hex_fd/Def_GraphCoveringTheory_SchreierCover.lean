-- Prove2me | Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
-- name    : GraphCoveringTheory_SchreierCover
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:02:19.693405+00:00
-- url     : https://prove2.me/theorems/d3fd374c-17cd-5ecb-85b9-303c385d1823
-- title:
--   Schreier Cover
-- statement:
--   Definitions and structural lemmas for Schreier Cover, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/GraphCoveringTheory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Schreier index formula via finite covering graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/SchreierCover.lean

import Mathlib.CategoryTheory.Action
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
namespace GraphCoveringTheory
abbrev CoverVertex (α : Type u) (A : Type u) [MulAction (FreeGroup α) A] :=
  ActionCategory (FreeGroup α) A
instance coverQuiver (α : Type u) (A : Type u) [MulAction (FreeGroup α) A] :
    Quiver (CoverVertex α A) where
  Hom x y := {e : α // FreeGroup.of e • x.back = y.back}
inductive Rose (α : Type u) : Type u where
  | point : Rose α
instance roseQuiver (α : Type u) : Quiver (Rose α) where
  Hom _ _ := α
def coverProjection (α : Type u) (A : Type u) [MulAction (FreeGroup α) A] :
    CoverVertex α A ⥤q Rose α where
  obj _ := Rose.point
  map e := e.val
def coverStarEquiv (α : Type u) (A : Type u) [MulAction (FreeGroup α) A]
    (x : CoverVertex α A) :
    Quiver.Star x ≃ Quiver.Star (Rose.point : Rose α) where
  toFun f := ⟨Rose.point, f.2.val⟩
  invFun e :=
    ⟨((FreeGroup.of e.2 • x.back : A) : CoverVertex α A),
      ⟨e.2, rfl⟩⟩
  left_inv := by
    rintro ⟨y, e⟩
    have hy :
        ((FreeGroup.of e.val • x.back : A) : CoverVertex α A) = y := by
      rcases y with ⟨⟨⟩, y⟩
      exact congrArg (fun z : A => (z : CoverVertex α A)) e.property
    apply Sigma.subtype_ext hy
    rfl
  right_inv := by
    rintro ⟨_, e⟩
    rfl
def coverCostarEquiv (α : Type u) (A : Type u) [MulAction (FreeGroup α) A]
    (x : CoverVertex α A) :
    Quiver.Costar x ≃ Quiver.Costar (Rose.point : Rose α) where
  toFun f := ⟨Rose.point, f.2.val⟩
  invFun e :=
    ⟨(((FreeGroup.of e.2)⁻¹ • x.back : A) : CoverVertex α A),
      ⟨e.2, by simp⟩⟩
  left_inv := by
    rintro ⟨y, e⟩
    have hy :
        (((FreeGroup.of e.val)⁻¹ • x.back : A) : CoverVertex α A) = y := by
      have heq : (FreeGroup.of e.val)⁻¹ • x.back = y.back :=
        inv_smul_eq_iff.mpr e.property.symm
      rcases y with ⟨⟨⟩, y⟩
      exact congrArg (fun z : A => (z : CoverVertex α A)) heq
    apply Sigma.subtype_ext hy
    rfl
  right_inv := by
    rintro ⟨_, e⟩
    rfl
@[reducible] def freeActionGroupoidIsFree (α : Type u) (A : Type u)
    [MulAction (FreeGroup α) A] :
    IsFreeGroupoid (ActionCategory (FreeGroup α) A) where
  quiverGenerators :=
    ⟨fun a b => {e : α // FreeGroup.of e • a.back = b.back}⟩
  of := fun (e : Subtype _) => ⟨FreeGroup.of e, e.property⟩
  unique_lift := by
    intro X _ f
    let f' : α → (A → X) ⋊[mulAutArrow] FreeGroup α := fun e =>
      ⟨fun b => @f ⟨(), _⟩ ⟨(), b⟩ ⟨e, smul_inv_smul _ b⟩, FreeGroup.of e⟩
    let F' : FreeGroup α →* (A → X) ⋊[mulAutArrow] FreeGroup α :=
      FreeGroup.lift f'
    refine ⟨ActionCategory.uncurry F' ?_, ?_, ?_⟩
    · suffices SemidirectProduct.rightHom.comp F' = MonoidHom.id _ by
        exact DFunLike.ext_iff.mp this
      apply FreeGroup.ext_hom
      intro e
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      rfl
    · rintro ⟨⟨⟩, a : A⟩ ⟨⟨⟩, b⟩ ⟨e, h : FreeGroup.of e • a = b⟩
      change (F' (FreeGroup.of _)).left _ = _
      rw [FreeGroup.lift_apply_of]
      cases inv_smul_eq_iff.mpr h.symm
      rfl
    · intro E hE
      have hEF : ActionCategory.curry E = F' := by
        apply FreeGroup.ext_hom
        intro e
        ext b
        · change E.map (ActionCategory.homOfPair b (FreeGroup.of e)) =
            (FreeGroup.lift f' (FreeGroup.of e)).left b
          rw [FreeGroup.lift_apply_of]
          change E.map (ActionCategory.homOfPair b (FreeGroup.of e)) =
            @f (((FreeGroup.of e)⁻¹ • b : A) : ActionCategory (FreeGroup α) A)
              (b : ActionCategory (FreeGroup α) A)
              ⟨e, smul_inv_smul (FreeGroup.of e) b⟩
          have h := hE
            (((FreeGroup.of e)⁻¹ • b : A) : ActionCategory (FreeGroup α) A)
            (b : ActionCategory (FreeGroup α) A)
            (⟨e, smul_inv_smul (FreeGroup.of e) b⟩)
          rw [← h]
          congr 1
        · rfl
      apply Functor.hext
      · intro
        apply Unit.ext
      · refine ActionCategory.cases ?_
        intros
        dsimp [ActionCategory.uncurry]
        erw [← hEF]
        rfl
end GraphCoveringTheory


