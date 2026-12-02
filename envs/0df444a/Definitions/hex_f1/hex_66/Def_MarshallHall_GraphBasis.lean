-- Prove2me | Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
-- name    : MarshallHall_GraphBasis
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:06:30.636488+00:00
-- url     : https://prove2.me/theorems/f166de28-a329-5296-adcd-88804f0a5d5c
-- title:
--   Graph Basis
-- statement:
--   Definitions and structural lemmas for Graph Basis, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GraphBasis.lean

import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
namespace MarshallHall
universe u
abbrev CoverVertex (α : Type u) (A : Type u) [MulAction (FreeGroup α) A] :=
  ActionCategory (FreeGroup α) A
instance coverQuiver (α : Type u) (A : Type u) [MulAction (FreeGroup α) A] :
    Quiver (CoverVertex α A) where
  Hom x y := {e : α // FreeGroup.of e • x.back = y.back}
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
        · dsimp only [ActionCategory.curry]
          change E.map (ActionCategory.homOfPair b (FreeGroup.of e)) =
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
        apply heq_of_eq
        dsimp [ActionCategory.uncurry, ActionCategory.homOfPair]
        rw [← hEF]
        rfl
noncomputable def spanningTreeBasis {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)))
    [Arborescence T] :
    FreeGroupBasis
      ((wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ : Set _)
      (End (show G from root T)) := by
  classical
  let X : Set _ := (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ
  apply FreeGroupBasis.ofUniqueLift X
    (fun e => IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e.val.hom))
  intro Y _ f
  let f' : Labelling (IsFreeGroupoid.Generators G) Y := fun a b e =>
    if h : e ∈ wideSubquiverSymmetrify T a b then 1 else f ⟨⟨a, b, e⟩, h⟩
  rcases IsFreeGroupoid.unique_lift f' with ⟨F', hF', uF'⟩
  refine ⟨F'.mapEnd _, ?_, ?_⟩
  · suffices ∀ {x y} (q : x ⟶ y),
        F'.map (IsFreeGroupoid.SpanningTree.loopOfHom T q) = (F'.map q : Y) by
      rintro ⟨⟨a, b, e⟩, h⟩
      dsimp [Functor.mapEnd]
      erw [this, hF']
      exact dif_neg h
    intro x y q
    suffices ∀ {a} (p : Path (root T) a), F'.map (IsFreeGroupoid.SpanningTree.homOfPath T p) = 1 by
      simp only [IsFreeGroupoid.SpanningTree.loopOfHom, IsFreeGroupoid.SpanningTree.treeHom,
        Functor.map_comp, Functor.map_inv, comp_as_mul, inv_as_inv]
      erw [this, this]
      simp
    intro a p
    induction p with
    | nil =>
        erw [IsFreeGroupoid.SpanningTree.homOfPath.eq_def]
        simpa only [id_as_one] using! F'.map_id _
    | cons p e ih =>
        erw [IsFreeGroupoid.SpanningTree.homOfPath.eq_def, F'.map_comp, comp_as_mul, ih, mul_one]
        rcases e with ⟨e | e, eT⟩
        · erw [hF']
          exact dif_pos (Or.inl eT)
        · erw [F'.map_inv, inv_as_inv, inv_eq_one, hF']
          exact dif_pos (Or.inr eT)
  · intro E hE
    ext x
    suffices (IsFreeGroupoid.SpanningTree.functorOfMonoidHom T E).map x = F'.map x by
      simpa only [IsFreeGroupoid.SpanningTree.loopOfHom,
        IsFreeGroupoid.SpanningTree.functorOfMonoidHom, IsIso.inv_id,
        IsFreeGroupoid.SpanningTree.treeHom_root, Category.id_comp, Category.comp_id] using! this
    congr
    apply uF'
    intro a b e
    change E (IsFreeGroupoid.SpanningTree.loopOfHom T _) = dite _ _ _
    split_ifs with h
    · rw [IsFreeGroupoid.SpanningTree.loopOfHom_eq_id T e h]
      change E (1 : End (show G from root T)) = 1
      exact E.map_one
    · exact hE ⟨⟨a, b, e⟩, h⟩
end MarshallHall


