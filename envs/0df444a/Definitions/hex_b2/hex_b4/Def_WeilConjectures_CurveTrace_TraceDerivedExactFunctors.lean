-- Prove2me | Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
-- name    : WeilConjectures_CurveTrace_TraceDerivedExactFunctors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:24:37.189843+00:00
-- url     : https://prove2.me/theorems/b2b40d99-2388-5d17-b52c-a8fc66cf34b7
-- title:
--   Derived functors of exact functors
-- statement:
--   For exact additive functors between abelian categories: `derivedNatIso`: an isomorphism of functors induces one of derived functors; `derivedCompIso`: $D(H)\circ D(F)\cong D(H\circ F)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived functors of exact functors -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Derived functors of isomorphic exact functors are isomorphic. -/
def derivedNatIso (e : F ≅ G) : F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)).preimageIso
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Derived functors of exact functors compose. -/
def derivedCompIso : F.mapDerivedCategory ⋙ H.mapDerivedCategory ≅ (F ⋙ H).mapDerivedCategory :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory E)).preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors H.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) H.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)) DerivedCategory.Q ≪≫
      (F ⋙ H).mapDerivedCategoryFactors.symm)
end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal


