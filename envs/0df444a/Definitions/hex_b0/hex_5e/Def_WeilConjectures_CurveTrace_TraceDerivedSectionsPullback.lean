-- Prove2me | Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
-- name    : WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:36:04.837975+00:00
-- url     : https://prove2.me/theorems/b05e6060-bd02-5600-a70a-caa60c8bc7a0
-- title:
--   Derived global sections are invariant under isomorphisms
-- statement:
--   For an isomorphism $f:X\to Y$: `pulledSectionsUnit`, `pulledSectionsComparison`: the comparison between the derived functor of $\Gamma\circ f^{*}$ and $R\Gamma\circ f^{*}$, an isomorphism on injective complexes and hence everywhere (instances); `nativeDerivedSectionsPullbackIso`: $R\Gamma(Y,-)\cong R\Gamma(X,f^{*}-)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
import Definitions.hex_0d.hex_fc.Def_WeilConjectures_CurveTrace_TraceSectionsPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections are invariant under isomorphisms -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- The unit comparing sections after pullback. -/
def pulledSectionsUnit :
    (coefficientPullback n f ⋙ nativeSections X n).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh ⟶
    DerivedCategory.Plus.Qh ⋙
      (exactDerivedPlusFunctor (coefficientPullback n f) ⋙ nativeDerivedGlobalSections X n) :=
  (Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryPlusCompIso
      (Iso.refl (coefficientPullback n f ⋙ nativeSections X n))).symm
        DerivedCategory.Plus.Qh).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (coefficientPullback n f).mapHomotopyCategoryPlus
      (nativeSections X n).rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (pullbackPlusHomotopyIso n f).hom (nativeDerivedGlobalSections X n) ≫
    (Functor.associator _ _ _).hom

/-- The comparison of derived functors of sections after pullback. -/
def pulledSectionsComparison :
    (coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlus ⟶
      exactDerivedPlusFunctor (coefficientPullback n f) ⋙ nativeDerivedGlobalSections X n :=
  (coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlus.rightDerivedDesc
    (coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso (Sheaves Y n)) _ (pulledSectionsUnit n f)

@[reassoc]
theorem pulledSectionsComparison_fac (K : HomotopyCategory.Plus (Sheaves Y n)) :
    (coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlusUnit.app K ≫
      (pulledSectionsComparison n f).app (DerivedCategory.Plus.Qh.obj K) =
        (pulledSectionsUnit n f).app K :=
  (coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlus.rightDerived_fac_app
    (coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso (Sheaves Y n)) _ (pulledSectionsUnit n f) K

/-- The comparison is an isomorphism on injective complexes. Registered as an instance. -/
instance pulledSectionsComparison_injective
    (I : HomotopyCategory.Plus (InjectiveObject (Sheaves Y n))) :
    IsIso ((pulledSectionsComparison n f).app (DerivedCategory.Plus.Qh.obj
      ((InjectiveObject.ι (Sheaves Y n)).mapHomotopyCategoryPlus.obj I))) := by
  let J := (InjectiveObject.ι (Sheaves Y n)).mapHomotopyCategoryPlus.obj I
  letI (q : ℤ) : Injective
      (((coefficientPullback n f).mapHomotopyCategoryPlus.obj J).obj.as.X q) := by
    change Injective ((coefficientPullback n f).obj (J.obj.as.X q))
    infer_instance
  letI : IsIso ((pulledSectionsUnit n f).app J) := by
    dsimp only [pulledSectionsUnit, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  letI : IsIso ((coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlusUnit.app J ≫
      (pulledSectionsComparison n f).app (DerivedCategory.Plus.Qh.obj J)) := by
    rw [pulledSectionsComparison_fac]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((coefficientPullback n f ⋙ nativeSections X n).rightDerivedFunctorPlusUnit.app J) _

/-- The comparison is an isomorphism. Registered as an instance. -/
instance pulledSectionsComparison_isIso : IsIso (pulledSectionsComparison n f) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  let E := (InjectiveObject.ι (Sheaves Y n)).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  have h : IsIso ((pulledSectionsComparison n f).app (E.obj (E.objPreimage K))) :=
    pulledSectionsComparison_injective n f (E.objPreimage K)
  exact (NatTrans.isIso_app_iff_of_iso (pulledSectionsComparison n f) (E.objObjPreimageIso K)).1 h

/-- Derived global sections invariant under pullback by an isomorphism. -/
def nativeDerivedSectionsPullbackIso : nativeDerivedGlobalSections Y n ≅
    exactDerivedPlusFunctor (coefficientPullback n f) ⋙ nativeDerivedGlobalSections X n :=
  asIso (DerivedResolution.rightDerivedPlusMap (nativeSectionsPullbackIso n f).hom) ≪≫
    asIso (pulledSectionsComparison n f)

end WeilConjectures.CurveTrace.CompactFrobenius


