-- Prove2me | Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
-- name    : FiniteGraphFreeGroup_Cover
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T14:00:13.431517+00:00
-- url     : https://prove2.me/theorems/52e2120e-1420-5224-b951-fcf7495bf4c2
-- title:
--   Cover
-- statement:
--   Definitions and structural lemmas for Cover, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/GraphCoveringTheory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Schreier index formula via finite covering graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Cover.lean

import Mathlib.Combinatorics.Quiver.Covering
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
set_option autoImplicit true
open CategoryTheory Quiver
noncomputable section
universe u
namespace FiniteGraphFreeGroup
abbrev graphCoverVertex {V : Type u} [Quiver.{u} V] (root : V) :=
  Σ v : V, ((Quiver.FreeGroupoid.of V).obj root ⟶
    (Quiver.FreeGroupoid.of V).obj v)
instance graphCoverQuiver {V : Type u} [Quiver.{u} V] (root : V) :
    Quiver (graphCoverVertex root) where
  Hom x y := {e : x.1 ⟶ y.1 //
    x.2 ≫ (Quiver.FreeGroupoid.of V).map e = y.2}
def graphCoverProjection {V : Type u} [Quiver.{u} V] (root : V) :
    graphCoverVertex root ⥤q V where
  obj x := x.1
  map e := e.1
lemma graphCoverStar_ext {V : Type u} [Quiver.{u} V] {root : V}
    {x z y : graphCoverVertex root} (hy : z = y)
    {f : x ⟶ z} {e : x ⟶ y} (h : HEq f.1 e.1) :
    (⟨z, f⟩ : Quiver.Star x) = ⟨y, e⟩ := by
  cases hy
  refine Sigma.ext rfl ?_
  exact heq_of_eq (Subtype.ext (eq_of_heq h))
lemma graphCoverCostar_ext {V : Type u} [Quiver.{u} V] {root : V}
    {x z y : graphCoverVertex root} (hy : z = y)
    {f : z ⟶ x} {e : y ⟶ x} (h : HEq f.1 e.1) :
    (⟨z, f⟩ : Quiver.Costar x) = ⟨y, e⟩ := by
  cases hy
  refine Sigma.ext rfl ?_
  exact heq_of_eq (Subtype.ext (eq_of_heq h))
def graphCoverStarEquiv {V : Type u} [Quiver.{u} V] (root : V)
    (x : graphCoverVertex root) :
    Quiver.Star x ≃ Quiver.Star x.1 where
  toFun := (graphCoverProjection root).star x
  invFun := fun e =>
    ⟨⟨e.1, x.2 ≫ (Quiver.FreeGroupoid.of V).map e.2⟩,
      ⟨e.2, rfl⟩⟩
  left_inv := by
    rintro ⟨y, e⟩
    have hy :
        (⟨y.1, x.2 ≫ (Quiver.FreeGroupoid.of V).map e.1⟩ :
          graphCoverVertex root) = y := by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq e.property
    let z : graphCoverVertex root :=
      ⟨y.1, x.2 ≫ (Quiver.FreeGroupoid.of V).map e.1⟩
    let f : x ⟶ z := ⟨e.1, rfl⟩
    change (⟨z, f⟩ : Quiver.Star x) = ⟨y, e⟩
    exact graphCoverStar_ext hy HEq.rfl
  right_inv := by
    rintro ⟨y, e⟩
    rfl
def graphCoverCostarEquiv {V : Type u} [Quiver.{u} V] (root : V)
    (x : graphCoverVertex root) :
    Quiver.Costar x ≃ Quiver.Costar x.1 where
  toFun := (graphCoverProjection root).costar x
  invFun := fun e =>
    ⟨⟨e.1, x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.2)⟩,
      ⟨e.2, by simp [Category.assoc]⟩⟩
  left_inv := by
    rintro ⟨y, e⟩
    have hpath :
        x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) = y.2 := by
      calc
        x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) =
            (y.2 ≫ (Quiver.FreeGroupoid.of V).map e.1) ≫
              Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1) :=
          congrArg (fun q => q ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1))
            e.property.symm
        _ = y.2 := by simp [Category.assoc]
    have hy :
        (⟨y.1, x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1)⟩ :
          graphCoverVertex root) = y := by
      apply Sigma.ext
      · rfl
      · exact heq_of_eq hpath
    let z : graphCoverVertex root :=
      ⟨y.1, x.2 ≫ Groupoid.inv ((Quiver.FreeGroupoid.of V).map e.1)⟩
    let f : z ⟶ x := ⟨e.1, by simp [z, Category.assoc]⟩
    change (⟨z, f⟩ : Quiver.Costar x) = ⟨y, e⟩
    exact graphCoverCostar_ext hy HEq.rfl
  right_inv := by
    rintro ⟨y, e⟩
    rfl
end FiniteGraphFreeGroup


