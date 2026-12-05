-- Prove2me | Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
-- name    : WeilConjectures_CurveTrace_TraceConjugate
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:43.856156+00:00
-- url     : https://prove2.me/theorems/a7e08c6a-9372-54ff-bbab-3aaaba985055
-- title:
--   Conjugate transformations of pullback and pushforward of étale sheaves
-- statement:
--   For adjunctions $F\dashv G$, the unit of the adjunction transported along an isomorphism $G\simeq H$ is computed componentwise (`unit_ofNatIsoRight_app`). For morphisms of schemes $f:X\to Y$, $g:Y\to Z$, the conjugate (mate) of the isomorphism $(fg)^*\simeq f^*g^*$ is $(fg)_*\simeq g_*f_*$ (`pullbackComp_conj_hom`, `pullbackComp_conj_inv`), and the conjugate of an equality of morphisms is the corresponding equality (`eqToHom_conj`).
-- source:
--   Mac Lane, Categories for the Working Mathematician, IV.7 (conjugate transformations); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Conjugate transformations of pullback and pushforward of étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem unit_ofNatIsoRight_app {F : C ⥤ D} {G H : D ⥤ C} (adj : F ⊣ G) (e : G ≅ H) (c : C) :
    (adj.ofNatIsoRight e).unit.app c = adj.unit.app c ≫ e.hom.app (F.obj c) := by
  have := Adjunction.homEquiv_ofNatIsoRight_apply adj e (X := c) (Y := F.obj c) (f := 𝟙 _)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at this
  simpa using this

end Conj

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

theorem pullbackComp_conj_hom {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((𝒜 g).comp (𝒜 f)) (𝒜 (f ≫ g)) (smallEtalePullbackComp f g).hom =
      (smallEtalePushforwardComp f g).hom :=
  Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

theorem pullbackComp_conj_inv {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (𝒜 (f ≫ g)) ((𝒜 g).comp (𝒜 f)) (smallEtalePullbackComp f g).inv =
      (smallEtalePushforwardComp f g).inv := by
  rw [← cancel_mono (smallEtalePushforwardComp f g).hom, Iso.inv_hom_id, ← pullbackComp_conj_hom,
    conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]

theorem eqToHom_conj {X Y : Scheme.{0}} {g g' : X ⟶ Y} (e : g = g') :
    conjugateEquiv (𝒜 g') (𝒜 g) (eqToHom (congrArg smallEtalePullback e)) =
      eqToHom (congrArg smallEtalePushforward e.symm) := by
  subst e
  simp only [eqToHom_refl, conjugateEquiv_id]

end WeilConjectures.TraceFormula.Glue


