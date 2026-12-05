-- Prove2me | Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift
-- name    : WeilConjectures_HigherDirectImage_SpLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:53.785364+00:00
-- url     : https://prove2.me/theorems/ca444283-cf23-5dbb-bdac-e844436adfa4
-- title:
--   Lifting specializations and germ maps
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. The file proves that a generization in an étale neighbourhood lifts to a morphism of geometric points, introduces `ptW`, `germMap` ($m\mapsto[\sigma m]$ in the stalk at a point of $W$) and `BijAt w` (bijectivity of the germ map at $w\in W$), and relates germ maps through specialization maps.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 75.3 (tag 0GJ5), lifting specializations, p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting specializations and germ maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}}

section Lift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

theorem exists_pointHom_lift (V : S.Etale) (l : (Scheme.pointSmallEtale s).fiber.obj V)
    {v' : V.left} (hv : v' ⤳ l.left (default : Spec (.of Ω))) :
    ∃ (Ω' : Type u) (_ : Field Ω') (_ : IsSepClosed Ω') (t : Spec (.of Ω') ⟶ S)
      (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s),
      (α.hom.app V l).left (default : Spec (.of Ω')) = v' := by
  obtain ⟨f, hf, hflat⟩ := exists_lift s V l
  have hc : cPt s ≫ f.left = l.left := by
    rw [← restrSh_app_left, hf]
  have hv' : v' ⤳ f.left (IsLocalRing.closedPoint (OSh s)) := by
    rw [← cPt_default, ← Scheme.Hom.comp_apply, hc]
    exact hv
  obtain ⟨y, -, hy⟩ := Flat.generalizingMap f.left hv'
  refine ⟨_, inferInstance, inferInstance, geomPt (Spec (OSh s)) y ≫ tc s,
    pointHomOfSh s (geomPt (Spec (OSh s)) y) rfl, ?_⟩
  rw [pointHomOfSh_app s _ rfl V l f hf, Scheme.Hom.comp_apply, geomPt_default, hy]

end Lift

section Germ

variable (F : SmallEtaleAbelianSheaf S) (W : S.Etale) {M : Type*}
  (σ : M → ToType (F.obj.obj (op W)))

/-- The point of the étale neighbourhood `W` over a geometric point. -/
abbrev ptW {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ W.left) :
    (Scheme.pointSmallEtale (p ≫ W.hom)).fiber.obj W :=
  Over.homMk p rfl

/-- The germ map `m ↦ [σ m]` at a point of an étale neighbourhood. -/
def germMap {Ω : Type u} [Field Ω] [IsSepClosed Ω] {t : Spec (.of Ω) ⟶ S}
    (x : (Scheme.pointSmallEtale t).fiber.obj W) :
    M → ToType ((Scheme.pointSmallEtale t).sheafFiber.obj F) :=
  fun m ↦ (Scheme.pointSmallEtale t).toPresheafFiber W x F.obj (σ m)

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

lemma sp_comp_germMap {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
    (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
    (x : (Scheme.pointSmallEtale s).fiber.obj W) :
    sp α F ∘ germMap F W σ x = germMap F W σ (α.hom.app W x) :=
  funext fun m ↦ sp_germ_apply α F W x (σ m)

variable {F}

lemma bijective_germMap_iff (hF : SpBijective F) {s : Spec (.of Ω) ⟶ S}
    {t : Spec (.of Ω') ⟶ S} (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
    (x : (Scheme.pointSmallEtale s).fiber.obj W) :
    Function.Bijective (germMap F W σ x) ↔ Function.Bijective (germMap F W σ (α.hom.app W x)) := by
  rw [← sp_comp_germMap]
  exact (Function.Bijective.of_comp_iff' (hF Ω Ω' s t α) _).symm

variable (F) in

/-- The germ map is bijective at the point `w`. -/
def BijAt (w : W.left) : Prop :=
  Function.Bijective (germMap F W σ (ptW W (geomPt W.left w)))

end Germ

end WeilConjectures.HigherDirectImage.Sp


