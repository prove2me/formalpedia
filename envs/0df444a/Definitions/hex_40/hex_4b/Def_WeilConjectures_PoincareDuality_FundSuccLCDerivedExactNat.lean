-- Prove2me | Definitions.hex_40.hex_4b.Def_WeilConjectures_PoincareDuality_FundSuccLCDerivedExactNat
-- name    : WeilConjectures_PoincareDuality_FundSuccLCDerivedExactNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:23:09.228102+00:00
-- url     : https://prove2.me/theorems/404bd732-68f2-563d-bd6d-573099479ded
-- title:
--   Right derived functors of exact functors
-- statement:
--   Here `pullPlus` is the functor induced on bounded-below derived categories by an exact functor. For exact $F$, $RF\cong$ `pullPlus F`; isomorphic functors have isomorphic derived functors; $R(G\circ F)\cong G\circ RF$ for exact $G$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3c.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccLCDerivedComposeNat
import Definitions.hex_3f.hex_fc.Def_WeilConjectures_TraceFormula_GlueCtfClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Right derived functors of exact functors -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
open WeilConjectures.TraceFormula.Glue (isIso_rightDerivedFunctorPlusUnit_of_exact)

namespace WeilConjectures.PoincareDuality.FundSucc.LC

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A]

set_option backward.isDefEq.respectTransparency.types false in

/-- `RF ≅ pullPlus F` for an exact functor `F`. -/
def rightDerivedExactNatIso (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.rightDerivedFunctorPlus ≅ pullPlus F := by
  let Q : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A := DerivedCategory.Plus.Qh
  let W := HomotopyCategory.Plus.quasiIso A
  let H := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let η := F.rightDerivedFunctorPlusUnit
  have (K : HomotopyCategory.Plus A) : IsIso (η.app K) :=
    isIso_rightDerivedFunctorPlusUnit_of_exact F K
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  letI : Localization.Lifting Q W H F.rightDerivedFunctorPlus := ⟨(asIso η).symm⟩
  letI : Localization.Lifting Q W H (pullPlus F) := ⟨pullFactors F⟩
  exact Localization.liftNatIso Q W H H _ _ (Iso.refl H)

set_option backward.isDefEq.respectTransparency.types false in

/-- Isomorphic functors have isomorphic right derived functors. -/
def rightDerivedOfNatIso {F G : A ⥤ B} [F.Additive] [G.Additive] (a : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
  let h := (Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
    Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)
  Functor.rightDerivedNatIso _ _ F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso A) (Functor.isoWhiskerRight h DerivedCategory.Plus.Qh)

variable [EnoughInjectives B]

/-- `R(F ⋙ G) ≅ RF ⋙ G` for an exact functor `G`. -/
def rightDerivedPostExactNatIso (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ pullPlus G :=
  rightDerivedCompositionNatIsoOfUnits F G (fun _ ↦
    isIso_rightDerivedFunctorPlusUnit_of_exact G _) ≪≫
      Functor.isoWhiskerLeft _ (rightDerivedExactNatIso G)

end WeilConjectures.PoincareDuality.FundSucc.LC


