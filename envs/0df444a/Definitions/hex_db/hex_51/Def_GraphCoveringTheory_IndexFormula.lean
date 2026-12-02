-- Prove2me | Definitions.hex_db.hex_51.Def_GraphCoveringTheory_IndexFormula
-- name    : GraphCoveringTheory_IndexFormula
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:03:53.491065+00:00
-- url     : https://prove2.me/theorems/db514bb5-2853-5629-9b7e-dc46ea2ffb5e
-- title:
--   Index Formula
-- statement:
--   Definitions and structural lemmas for Index Formula, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/GraphCoveringTheory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Schreier index formula via finite covering graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/GraphCoveringTheory/IndexFormula.lean

import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.Tactic
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
namespace GraphCoveringTheory
noncomputable instance actionCategoryFintype (M : Type u) (A : Type u)
    [Monoid M] [MulAction M A] [Fintype A] : Fintype (ActionCategory M A) :=
  Fintype.ofEquiv A (ActionCategory.objEquiv M A)
noncomputable instance coverHomFintype (α : Type u) (A : Type u)
    [MulAction (FreeGroup α) A] [Fintype α] (a b : CoverVertex α A) :
    Fintype (a ⟶ b) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter (fun e : α => FreeGroup.of e • a.back = b.back)) (by simp)
def coverGeneratorTotalEquiv (α : Type u) (A : Type u)
    [MulAction (FreeGroup α) A] :
    Quiver.Total (CoverVertex α A) ≃ A × α where
  toFun e := ⟨e.left.back, e.hom.val⟩
  invFun e :=
    ⟨(e.1 : CoverVertex α A),
      ((FreeGroup.of e.2 • e.1 : A) : CoverVertex α A),
      ⟨e.2, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨x, y, ⟨e, h⟩⟩
    rcases x with ⟨_, x⟩
    rcases y with ⟨_, y⟩
    cases h
    rfl
  right_inv e := by
    rcases e with ⟨a, e⟩
    rfl
def freeActionGeneratorTotalEquiv (α : Type u) (A : Type u)
    [MulAction (FreeGroup α) A] :
    @Quiver.Total (CoverVertex α A)
      (freeActionGroupoidIsFree α A).quiverGenerators ≃ A × α where
  toFun e := ⟨e.left.back, e.hom.val⟩
  invFun e :=
    ⟨(e.1 : CoverVertex α A),
      ((FreeGroup.of e.2 • e.1 : A) : CoverVertex α A),
      ⟨e.2, rfl⟩⟩
  left_inv e := by
    rcases e with ⟨x, y, ⟨e, h⟩⟩
    rcases x with ⟨_, x⟩
    rcases y with ⟨_, y⟩
    cases h
    rfl
  right_inv e := by
    rcases e with ⟨a, e⟩
    rfl
noncomputable def freeGroupoidTree (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G] (r : G) :
    WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)) :=
  @geodesicSubtree
    (Symmetrify (IsFreeGroupoid.Generators G))
    (Quiver.symmetrifyQuiver (IsFreeGroupoid.Generators G))
    (show Symmetrify (IsFreeGroupoid.Generators G) from r)
    (@IsFreeGroupoid.generators_connected G _ _ _ r)
@[reducible] noncomputable def freeGroupoidTree_arborescence (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G] (r : G) :
    Arborescence (freeGroupoidTree G r) := by
  dsimp [freeGroupoidTree]
  exact @Quiver.geodesicArborescence
    (Symmetrify (IsFreeGroupoid.Generators G)) _
    (show Symmetrify (IsFreeGroupoid.Generators G) from r)
    (@IsFreeGroupoid.generators_connected G _ _ _ r)
noncomputable def freeGroupoidGeneratorSet (G : Type u) [Groupoid G]
    [IsFreeGroupoid G] [IsConnected G]
    [Fintype (IsFreeGroupoid.Generators G)]
    [∀ a b : IsFreeGroupoid.Generators G, Fintype (a ⟶ b)] (r : G) :
    Set (Quiver.Total (IsFreeGroupoid.Generators G)) :=
  (wideSubquiverEquivSetTotal
    (wideSubquiverSymmetrify (freeGroupoidTree G r)))ᶜ
noncomputable def generatorComplement (G : Type u) [Groupoid G]
    [IsFreeGroupoid G]
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))) :
    Set (Quiver.Total (IsFreeGroupoid.Generators G)) :=
  (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ
end GraphCoveringTheory


