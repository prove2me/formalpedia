-- Prove2me | Definitions.hex_3d.hex_e9.Def_WeilConjectures_Etale_DerivedBaseChangeFacAppDefs
-- name    : WeilConjectures_Etale_DerivedBaseChangeFacAppDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:38:42.455068+00:00
-- url     : https://prove2.me/theorems/3de98d08-9859-5651-838b-69f06a062b87
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instance)
-- statement:
--   For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`derivedBaseChangeSol_preservesInjective`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_90.Def_WeilConjectures_Etale_DerivedPushCocycle_DerivedPushCompositionNatIsoAssocDefs
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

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


open WeilConjectures.Etale.DerivedPushCocycle

namespace WeilConjectures.Homological

section MateComponent

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

end MateComponent

section DerivedMate

variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY] [Category* HY'] [Category* HX] [Category* HX']
  [Category* DY] [Category* DY'] [Category* DX] [Category* DX']
  {QY : HY ⥤ DY} {QY' : HY' ⥤ DY'} {QX : HX ⥤ DX} {QX' : HX' ⥤ DX'}
  {f : HY ⥤ HX} {f' : HY' ⥤ HX'} {gs : HX ⥤ HX'} {g : HX' ⥤ HX} {gs' : HY ⥤ HY'} {g' : HY' ⥤ HY}
  {Rf : DY ⥤ DX} {Rf' : DY' ⥤ DX'} {Lg : DX ⥤ DX'} {Rg : DX' ⥤ DX} {Lg' : DY ⥤ DY'}
  {Rg' : DY' ⥤ DY}
  (a' : gs' ⊣ g') (a : gs ⊣ g) (A' : Lg' ⊣ Rg') (A : Lg ⊣ Rg)
  (e : g' ⋙ f ⟶ f' ⋙ g) (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)
  (uf : f ⋙ QX ⟶ QY ⋙ Rf) (uf' : f' ⋙ QX' ⟶ QY' ⋙ Rf')
  (ug : g ⋙ QX ⟶ QX' ⋙ Rg) (ug' : g' ⋙ QY ⟶ QY' ⋙ Rg')
  (p : QX ⋙ Lg ≅ gs ⋙ QX') (p' : QY ⋙ Lg' ≅ gs' ⋙ QY')

end DerivedMate

section EchangeDerive

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

end EchangeDerive

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

end MateQuotient

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance derivedBaseChangeSol_preservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ injective_pushforward f _⟩

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

end WeilConjectures.Etale


