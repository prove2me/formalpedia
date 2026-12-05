-- Prove2me | Definitions.hex_a5.hex_45.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNat
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:25:13.150444+00:00
-- url     : https://prove2.me/theorems/a5452326-9bd3-554e-90f8-a9639ae41f4a
-- title:
--   Compactly supported pushforward along the identity
-- statement:
--   Here `pullPlus` is the functor induced on bounded-below derived categories by an exact functor. `pullPlus` of the identity and compactly supported pushforward along the identity are the identity.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_05.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward along the identity -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.FundSucc.LC

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance shriekFiniteLimitsLerayDom {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in
/-- `pullPlus` of the identity functor is the identity. -/
private def pullPlusIdentityNatIso (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] :
    pullPlus (𝟭 A) ≅ 𝟭 (DerivedCategory.Plus A) := by
  let Q : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let W := HomologicalComplex.quasiIso A (.up ℤ)
  let F := 𝟭 A
  let a : F.mapDerivedCategory ≅ 𝟭 (DerivedCategory A) :=
    (Localization.fullyFaithfulWhiskeringLeft Q W (DerivedCategory A)).preimageIso
      (F.mapDerivedCategoryFactors ≪≫
        Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso A (.up ℤ)) Q ≪≫
        Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm)
  exact ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι a ≪≫ Functor.rightUnitor _ ≪≫
      (Functor.leftUnitor _).symm)

set_option backward.isDefEq.respectTransparency.types false in
/-- Compactly supported pushforward along the identity is the identity. -/
private def shriekPushId (X : Scheme.{0}) :
    lerayShriekAb (𝟙 X) (𝟙 X) ≅ 𝟭 _ := by
  let A := SmallEtaleAbelianSheaf X
  let c := pullPlusIdentityNatIso A
  let a : pullPlus (shriek (𝟙 X)) ≅ 𝟭 _ :=
    (rightDerivedExactNatIso (shriek (𝟙 X))).symm ≪≫
      rightDerivedOfNatIso (shriekIdIso X) ≪≫ rightDerivedExactNatIso (𝟭 A) ≪≫ c
  let b : derivedPush (𝟙 X) ≅ 𝟭 _ :=
    rightDerivedOfNatIso (smallEtalePushforwardId X) ≪≫ rightDerivedExactNatIso (𝟭 A) ≪≫ c
  exact Functor.isoWhiskerRight a (derivedPush (𝟙 X)) ≪≫
    Functor.leftUnitor _ ≪≫ b

end WeilConjectures.PoincareDuality.FundSucc.LC


