-- Prove2me | Definitions.hex_92.hex_26.Def_WeilConjectures_Etale_FinitePushforward
-- name    : WeilConjectures_Etale_FinitePushforward
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:51:47.619722+00:00
-- url     : https://prove2.me/theorems/9226d07f-4491-4790-bf15-3885bcac0ba0
-- title:
--   Over an affine scheme, the base change of a finite morphism is the spectrum of a finite algebra
-- statement:
--   Let $f:Y\to X$ be a finite morphism of schemes and $g:\operatorname{Spec}A\to X$. There are a finite ring map $\psi:A\to B$ and an isomorphism $\operatorname{Spec}A\times_XY\cong\operatorname{Spec}B$ under which the first projection is $\operatorname{Spec}\psi$.
-- source:
--   Auxiliary statement of this formalization (standard algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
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
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_aa.hex_10.Def_WeilConjectures_Etale_FiniteSplitResidueFields
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Over an affine scheme, the base change of a finite morphism is the spectrum of a finite algebra -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]

lemma exists_spec_model {A : CommRingCat.{u}} (g : Spec A ⟶ X) :
    ∃ (B : CommRingCat.{u}) (ψ : A ⟶ B) (e : pullback g f ≅ Spec B),
      ψ.hom.Finite ∧ e.hom ≫ Spec.map ψ = pullback.fst g f := by
  have : IsAffine (pullback g f) := isAffine_of_isAffineHom (pullback.fst g f)
  refine ⟨Γ(pullback g f, ⊤), (Scheme.ΓSpecIso A).inv ≫ (pullback.fst g f).appTop,
    (pullback g f).isoSpec, ?_, ?_⟩
  · have h1 := (pullback.fst g f).finite_appTop
    rw [CommRingCat.hom_comp]
    exact RingHom.Finite.comp h1 (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm.surjective)
  · rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

end WeilConjectures.Etale


