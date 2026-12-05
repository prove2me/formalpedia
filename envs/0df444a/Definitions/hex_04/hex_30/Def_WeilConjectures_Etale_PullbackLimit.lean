-- Prove2me | Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
-- name    : WeilConjectures_Etale_PullbackLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:40.150932+00:00
-- url     : https://prove2.me/theorems/04302dc9-174b-5f45-96ba-516993623b10
-- title:
--   Base change of a connected limit
-- statement:
--   Let $C$ be a category with pullbacks, $S$ and $Y$ objects, $f\colon Y\to S$, and $D\colon I\to C$ a diagram over $S$: morphisms $t_i\colon D_i\to S$ compatible with the transition maps. Let $c$ be a cone over $D$.
--
--   - The diagram $i\mapsto Y\times_SD_i$ and the cone $Y\times_S c\to Y\times_SD_i$ over it are defined.
--   - If $I$ is connected and $c$ is a limit cone, then $Y\times_S c$ is a limit cone: $Y\times_S\varprojlim D_i=\varprojlim(Y\times_SD_i)$.
--
--   Connectedness is used to see that the components towards $Y$ of a cone agree; no filteredness is assumed.
-- source:
--   Elementary category theory; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a connected limit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category C] [HasPullbacks C] {I : Type*} [Category I]
  {S Y : C} (f : Y ⟶ S) (D : I ⥤ C) (t : ∀ i, D.obj i ⟶ S)
  (htw : ∀ {i j : I} (a : i ⟶ j), D.map a ≫ t j = t i)

/-- The diagram `i ↦ Y ×_S D i` obtained by base change of a diagram over `S`. -/
abbrev pbDiagram : I ⥤ C where
  obj i := pullback f (t i)
  map {i j} a := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map a)
    (by rw [Category.assoc, htw a, pullback.condition])
  map_id i := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp]
    · rw [pullback.lift_snd, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp a b := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc,
        pullback.lift_snd, CategoryTheory.Functor.map_comp, Category.assoc]

@[simp]
lemma pbDiagram_obj (i : I) : (pbDiagram f D t htw).obj i = pullback f (t i) := rfl

lemma pbDiagram_map_fst {i j : I} (a : i ⟶ j) :
    (pbDiagram f D t htw).map a ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

lemma pbDiagram_map_snd {i j : I} (a : i ⟶ j) :
    (pbDiagram f D t htw).map a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ D.map a :=
  pullback.lift_snd _ _ _

variable {c : Cone D} (tc : c.pt ⟶ S) (ht : ∀ i, c.π.app i ≫ t i = tc)

/-- The morphism from `Y ×_S c.pt` to `Y ×_S D i` induced by a cone `c` over `D`. -/
def pbConeπ (i : I) : pullback f tc ⟶ pullback f (t i) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c.π.app i)
    (by rw [Category.assoc, ht i, pullback.condition])

lemma pbConeπ_fst (i : I) : pbConeπ f D t tc ht i ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

lemma pbConeπ_snd (i : I) :
    pbConeπ f D t tc ht i ≫ pullback.snd _ _ = pullback.snd _ _ ≫ c.π.app i :=
  pullback.lift_snd _ _ _

lemma pbConeπ_comp_map {i j : I} (a : i ⟶ j) :
    pbConeπ f D t tc ht i ≫ (pbDiagram f D t htw).map a = pbConeπ f D t tc ht j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pbDiagram_map_fst, pbConeπ_fst, pbConeπ_fst]
  · rw [Category.assoc, pbDiagram_map_snd, ← Category.assoc, pbConeπ_snd, Category.assoc, c.w,
      pbConeπ_snd]

include ht in

/-- The cone with apex `Y ×_S c.pt` over the base-changed diagram. -/
def pbCone : Cone (pbDiagram f D t htw) where
  pt := pullback f tc
  π :=
    { app i := pbConeπ f D t tc ht i
      naturality {_ _} a := (Category.id_comp _).trans (pbConeπ_comp_map f D t htw tc ht a).symm }

@[simp]
lemma pbCone_π_app (i : I) : (pbCone f D t htw tc ht).π.app i = pbConeπ f D t tc ht i := rfl

variable [IsConnected I] {D t htw}

lemma pbCone_fst_const (s : Cone (pbDiagram f D t htw)) (i j : I) :
    s.π.app i ≫ pullback.fst _ _ = s.π.app j ≫ pullback.fst _ _ := by
  refine constant_of_preserves_morphisms (fun k ↦ s.π.app k ≫ pullback.fst f (t k))
    (fun k₁ k₂ a ↦ ?_) i j
  dsimp only
  rw [← s.w a, Category.assoc, pbDiagram_map_fst]

variable (hc : IsLimit c)

/-- The morphism to the limit of `D` induced by a cone over the base-changed diagram. -/
def pbLiftSnd (s : Cone (pbDiagram f D t htw)) : s.pt ⟶ c.pt :=
  hc.lift ⟨s.pt,
    { app i := s.π.app i ≫ pullback.snd _ _
      naturality {i j} a := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        rw [← s.w a, Category.assoc, Category.assoc, pbDiagram_map_snd] }⟩

omit [IsConnected I] in
lemma pbLiftSnd_π (s : Cone (pbDiagram f D t htw)) (i : I) :
    pbLiftSnd f hc s ≫ c.π.app i = s.π.app i ≫ pullback.snd _ _ :=
  hc.fac _ i

include ht in
lemma pbLift_condition (s : Cone (pbDiagram f D t htw)) :
    (s.π.app (Classical.arbitrary I) ≫ pullback.fst _ _) ≫ f = pbLiftSnd f hc s ≫ tc := by
  rw [← ht (Classical.arbitrary I), ← Category.assoc, pbLiftSnd_π, Category.assoc,
    Category.assoc, pullback.condition]

/-- For a connected index category, the base change of a limit cone is a limit cone. -/
def isLimitPbCone : IsLimit (pbCone f D t htw tc ht) where
  lift s := pullback.lift (s.π.app (Classical.arbitrary I) ≫ pullback.fst _ _)
    (pbLiftSnd f hc s) (pbLift_condition f tc ht hc s)
  fac s i := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans
        ((congrArg _ (pbConeπ_fst f D t tc ht i)).trans ((pullback.lift_fst _ _ _).trans ?_))
      exact pbCone_fst_const f s _ i
    · refine (Category.assoc _ _ _).trans
        ((congrArg _ (pbConeπ_snd f D t tc ht i)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c.π.app i) (pullback.lift_snd _ _ _)).trans (pbLiftSnd_π f hc s i))
  uniq s m hm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hm, pbCone_π_app, Category.assoc]
      exact (congrArg (m ≫ ·) (pbConeπ_fst f D t tc ht _)).symm
    · rw [pullback.lift_snd]
      refine hc.hom_ext fun j ↦ ?_
      rw [pbLiftSnd_π, ← hm, pbCone_π_app, Category.assoc, Category.assoc]
      exact (congrArg (m ≫ ·) (pbConeπ_snd f D t tc ht j)).symm

end WeilConjectures.Etale


