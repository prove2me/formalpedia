-- Prove2me | Definitions.hex_b3.hex_6e.Def_WeilConjectures_Etale_ExactLeftDerivedBaseChangeFacAppQuotientDefs
-- name    : WeilConjectures_Etale_ExactLeftDerivedBaseChangeFacAppQuotientDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:03.317806+00:00
-- url     : https://prove2.me/theorems/b36ed94e-7e0d-5a26-9252-0a272cdb72d8
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instance)
-- statement:
--   For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`derivedBaseChangeComplex_preservesInjective`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_e9.Def_WeilConjectures_Etale_DerivedBaseChangeFacAppDefs
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of étale abelian sheaves preserves injectives (local instance) -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (injective_pushforward)

namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance derivedBaseChangeComplex_preservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ injective_pushforward f _⟩

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

end WeilConjectures.Etale


