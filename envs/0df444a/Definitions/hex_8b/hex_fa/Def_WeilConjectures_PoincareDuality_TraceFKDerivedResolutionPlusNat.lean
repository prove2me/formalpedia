-- Prove2me | Definitions.hex_8b.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat
-- name    : WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:45.169652+00:00
-- url     : https://prove2.me/theorems/8bfa10ca-d704-5161-9f5a-45b6ec6c7077
-- title:
--   Injective resolutions as bounded-below complexes
-- statement:
--   `resolutionPlus R`: an injective resolution as a bounded-below complex; `toResolutionPlus R`: the isomorphism $G[0]\to R$ in the derived category.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injective resolutions as bounded-below complexes -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open WeilConjectures.TraceFormula.Proj (plusQIso)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {G G' : A} {α : G ⟶ G'} (R : InjectiveResolution G) (R' : InjectiveResolution G')

/-- An injective resolution, as a bounded-below complex. -/
def resolutionPlus : CochainComplex.Plus A :=
  ⟨R.cochainComplex, ⟨0, inferInstance⟩⟩

/-- A map of resolutions, as a map of bounded-below complexes. -/
def resolutionPlusMap (φ : InjectiveResolution.Hom R R' α) :
    resolutionPlus R ⟶ resolutionPlus R' :=
  ObjectProperty.homMk φ.hom'

/-- The map `G[0] ⟶ R` in the bounded-below derived category. -/
def toResolutionPlus :
    (DerivedCategory.Plus.singleFunctor A 0).obj G ⟶ DerivedCategory.Plus.Q.obj (resolutionPlus R) :=
  DerivedCategory.Plus.ι.preimage
    ((singleFunctorIsoCompQ A 0).hom.app G ≫ DerivedCategory.Q.map R.ι' ≫
      (plusQIso (resolutionPlus R)).inv)

set_option backward.isDefEq.respectTransparency.types false in
private lemma map_toResolutionPlus :
    DerivedCategory.Plus.ι.map (toResolutionPlus R) =
      (singleFunctorIsoCompQ A 0).hom.app G ≫ DerivedCategory.Q.map R.ι' ≫
        (plusQIso (resolutionPlus R)).inv := by
  exact DerivedCategory.Plus.ι.map_preimage _

/-- `toResolutionPlus R` is an isomorphism. Registered as an instance. -/
instance instIsIsoPlusToResolutionPlus : IsIso (toResolutionPlus R) := by
  have h : IsIso (DerivedCategory.Plus.ι.map (toResolutionPlus R)) := by
    rw [map_toResolutionPlus]
    exact IsIso.comp_isIso' ((singleFunctorIsoCompQ A 0).app G).isIso_hom
      (IsIso.comp_isIso' ((DerivedCategory.isIso_Q_map_iff_quasiIso A R.ι').mpr inferInstance)
        (plusQIso (resolutionPlus R)).isIso_inv)
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι _

set_option backward.isDefEq.respectTransparency.types false in
lemma toResolutionPlus_naturality (φ : InjectiveResolution.Hom R R' α) :
    (DerivedCategory.Plus.singleFunctor A 0).map α ≫ toResolutionPlus R' =
      toResolutionPlus R ≫ DerivedCategory.Plus.Q.map (resolutionPlusMap R R' φ) := by
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp, map_toResolutionPlus]
  let L := resolutionPlus R
  let L' := resolutionPlus R'
  let e := singleFunctorIsoCompQ A 0
  let r := DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (resolutionPlusMap R R' φ))
  let z := DerivedCategory.Q.map φ.hom'
  have hAug : (DerivedCategory.singleFunctor A 0).map α ≫
      (e.hom.app G' ≫ DerivedCategory.Q.map R'.ι') =
    (e.hom.app G ≫ DerivedCategory.Q.map R.ι') ≫ z := by
    rw [← Category.assoc, e.hom.naturality α]
    simp only [Functor.comp_map, Category.assoc]
    rw [← Functor.map_comp, ← φ.ι'_comp_hom', Functor.map_comp]
  have hq : z ≫ (plusQIso L').inv = (plusQIso L).inv ≫ r :=
    (DerivedCategory.quotientCompQhIso A).inv.naturality φ.hom'
  change (DerivedCategory.singleFunctor A 0).map α ≫
      (e.hom.app G' ≫ DerivedCategory.Q.map R'.ι' ≫ (plusQIso L').inv) =
    (e.hom.app G ≫ DerivedCategory.Q.map R.ι' ≫ (plusQIso L).inv) ≫ r
  calc
    _ = ((DerivedCategory.singleFunctor A 0).map α ≫
        (e.hom.app G' ≫ DerivedCategory.Q.map R'.ι')) ≫ (plusQIso L').inv := by
      simp only [Category.assoc]
    _ = ((e.hom.app G ≫ DerivedCategory.Q.map R.ι') ≫ z) ≫ (plusQIso L').inv :=
      congrArg (fun v ↦ v ≫ (plusQIso L').inv) hAug
    _ = (e.hom.app G ≫ DerivedCategory.Q.map R.ι') ≫ ((plusQIso L).inv ≫ r) := by
      exact (Category.assoc _ _ _).trans (congrArg (fun v ↦
        (e.hom.app G ≫ DerivedCategory.Q.map R.ι') ≫ v) hq)
    _ = _ := by simp only [Category.assoc]

end WeilConjectures.PoincareDuality.TraceFK


