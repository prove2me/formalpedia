-- Prove2me | Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
-- name    : FiniteFields_Etale_FunctorialityIdentity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:10:47.704501+00:00
-- url     : https://prove2.me/theorems/cf4babda-d9da-4e8c-bfc7-5f56e479bbd7
-- title:
--   Direct and inverse image along the identity
-- statement:
--   Let $X$ be a scheme. This bundle supplements the functoriality of abelian étale sheaves with the case of the identity morphism.
--
--   - Base change of the small étale site along $\mathrm{id}_X$ is naturally isomorphic to the identity functor (an auxiliary, private, isomorphism).
--   - $(\mathrm{id}_X)_*\cong\mathrm{id}$ on abelian étale sheaves.
--   - $(\mathrm{id}_X)^*\cong\mathrm{id}$, deduced from the previous isomorphism by uniqueness of left adjoints.
--
--   It complements the bundle `FiniteFields_Etale_Functoriality`, which is not modified.
-- source:
--   Elementary; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Direct and inverse image along the identity -/

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u

set_option backward.isDefEq.respectTransparency.types false

private def smallEtaleBaseChangeIdIso (X : Scheme.{u}) :
    smallEtaleBaseChange (𝟙 X) ≅
      (𝟭 _ : SmallEtaleSite X ⥤ SmallEtaleSite X) := by
  letI : (Scheme.Etale.forget X).Full :=
    (Scheme.Etale.forgetFullyFaithful X).full
  letI : (Scheme.Etale.forget X).Faithful :=
    (Scheme.Etale.forgetFullyFaithful X).faithful
  exact Functor.fullyFaithfulCancelRight (Scheme.Etale.forget X) <|
      MorphismProperty.Over.pullbackCompForgetIso
          (P := @AlgebraicGeometry.Etale) (Q := ⊤) (𝟙 X) ≪≫
        Functor.isoWhiskerLeft (Scheme.Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
        Functor.rightUnitor (Scheme.Etale.forget X) ≪≫
        (Functor.leftUnitor (Scheme.Etale.forget X)).symm

/-- The direct image of abelian étale sheaves along the identity morphism is naturally isomorphic to the identity functor. -/
def smallEtalePushforwardId (X : Scheme.{u}) :
    smallEtalePushforward (𝟙 X) ≅
      (𝟭 _ : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X) :=
  Functor.sheafPushforwardContinuousId'
    (smallEtaleBaseChangeIdIso X) Ab.{u + 1} (smallEtaleSiteTopology X)

/-- The inverse image of abelian étale sheaves along the identity morphism is naturally isomorphic to the identity functor. -/
def smallEtalePullbackId (X : Scheme.{u}) :
    smallEtalePullback (𝟙 X) ≅
      (𝟭 _ : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X) :=
  Adjunction.leftAdjointIdIso
    (smallEtalePullbackPushforwardAdjunction (𝟙 X)) (smallEtalePushforwardId X)

end FiniteFields.Etale


