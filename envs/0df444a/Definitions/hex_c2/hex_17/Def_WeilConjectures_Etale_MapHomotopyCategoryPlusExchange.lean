-- Prove2me | Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
-- name    : WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:33:53.348594+00:00
-- url     : https://prove2.me/theorems/c2175c91-f864-5000-9cba-7eacb18ad1ee
-- title:
--   Exchange isomorphisms and the derived base change map for étale sheaves
-- statement:
--   * For an isomorphism $\varepsilon:G\circ F\cong G'\circ F'$ of additive functors, `mapHomotopyCategoryPlusExchange ε` is the induced map on $K^+$, and `rightDerivedExchange ε` the induced isomorphism $RG\circ RF\cong RG'\circ RF'$ (through the composition isomorphisms of right derived functors).\n* `derivedPull g` is $g^{*+}$ on $D^+$ of étale sheaves, with the adjunction $g^{*+}\dashv Rg_*$ (`derivedPullPushAdjunction`).\n* For a commutative square $g'f=f'g$: `smallEtalePushforwardExchange` is $f_*g'_*\cong g_*f'_*$; `smallEtaleBaseChangeMap` is its mate $g^*f_*\to f'_*g'^*$; `derivedPushExchange` is $Rf_*Rg'_*\cong Rg_*Rf'_*$; `derivedBaseChange` is its mate $g^{*}Rf_*\to Rf'_*g'^{*}$, the derived base change map.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_8a.Def_WeilConjectures_Homological_ExactLeftDerivedRightAdjunction
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exchange isomorphisms and the derived base change map for étale sheaves -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Proj (injective_pushforward)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso rightDerivedCompositionNatIso)

namespace WeilConjectures.Homological

section Echange

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]

/-- The map `K⁺(F) ⋙ K⁺(G) ⟶ K⁺(F') ⋙ K⁺(G')` induced by `ε : F ⋙ G ≅ F' ⋙ G'`. -/
def mapHomotopyCategoryPlusExchange (ε : F ⋙ G ≅ F' ⋙ G') :
    F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus ⟶
      F'.mapHomotopyCategoryPlus ⋙ G'.mapHomotopyCategoryPlus :=
  (Functor.mapHomotopyCategoryPlusCompIso ε).hom ≫
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F' ⋙ G'))).inv

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [CategoryTheory.EnoughInjectives A] [CategoryTheory.EnoughInjectives B]
  [CategoryTheory.EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

/-- The isomorphism `RF ⋙ RG ≅ RF' ⋙ RG'` induced by `ε`. -/
def rightDerivedExchange (ε : F ⋙ G ≅ F' ⋙ G') :
    F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅
      F'.rightDerivedFunctorPlus ⋙ G'.rightDerivedFunctorPlus :=
  (rightDerivedCompositionNatIso F G).symm ≪≫ rightDerivedOfNatIso ε ≪≫
    rightDerivedCompositionNatIso F' G'

end Echange

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The pullback `g^*` on `D⁺` of abelian étale sheaves. -/
abbrev derivedPull {X' X : Scheme.{0}} (g : X' ⟶ X) :
    DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤
      DerivedCategory.Plus (SmallEtaleAbelianSheaf X') :=
  pullPlus (smallEtalePullback g)

/-- The adjunction `g^* ⊣ R g_*` on `D⁺`. -/
def derivedPullPushAdjunction {X' X : Scheme.{0}} (g : X' ⟶ X) :
    derivedPull g ⊣ (smallEtalePushforward g).rightDerivedFunctorPlus :=
  exactLeftDerivedRightAdjunction (smallEtalePullbackPushforwardAdjunction g)

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

/-- The isomorphism `g'_* ⋙ f_* ≅ f'_* ⋙ g_*` of a commutative square. -/
def smallEtalePushforwardExchange (w : g' ≫ f = f' ≫ g) :
    smallEtalePushforward g' ⋙ smallEtalePushforward f ≅
      smallEtalePushforward f' ⋙ smallEtalePushforward g :=
  smallEtalePushforwardComp g' f ≪≫ eqToIso (congrArg smallEtalePushforward w) ≪≫
    (smallEtalePushforwardComp f' g).symm

/-- The base change map `g^* f_* ⟶ f'_* g'^*`, mate of `smallEtalePushforwardExchange`. -/
def smallEtaleBaseChangeMap (w : g' ≫ f = f' ≫ g) :
    smallEtalePushforward f ⋙ smallEtalePullback g ⟶
      smallEtalePullback g' ⋙ smallEtalePushforward f' :=
  (mateEquiv (smallEtalePullbackPushforwardAdjunction g')
    (smallEtalePullbackPushforwardAdjunction g)).symm (smallEtalePushforwardExchange w).hom

local instance derivedBaseChange_preservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ injective_pushforward f _⟩

/-- The isomorphism `R g'_* ⋙ R f_* ≅ R f'_* ⋙ R g_*` of a commutative square. -/
def derivedPushExchange (w : g' ≫ f = f' ≫ g) :
    (smallEtalePushforward g').rightDerivedFunctorPlus ⋙
        (smallEtalePushforward f).rightDerivedFunctorPlus ≅
      (smallEtalePushforward f').rightDerivedFunctorPlus ⋙
        (smallEtalePushforward g).rightDerivedFunctorPlus :=
  rightDerivedExchange (smallEtalePushforwardExchange w)

/-- The derived base change map `g^* R f_* ⟶ R f'_* g'^*`, mate of `derivedPushExchange`. -/
def derivedBaseChange (w : g' ≫ f = f' ≫ g) :
    (smallEtalePushforward f).rightDerivedFunctorPlus ⋙ derivedPull g ⟶
      derivedPull g' ⋙ (smallEtalePushforward f').rightDerivedFunctorPlus :=
  (mateEquiv (derivedPullPushAdjunction g') (derivedPullPushAdjunction g)).symm
    (derivedPushExchange w).hom

end WeilConjectures.Etale


