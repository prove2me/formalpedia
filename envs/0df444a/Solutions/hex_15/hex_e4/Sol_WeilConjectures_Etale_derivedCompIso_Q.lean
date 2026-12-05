-- Prove2me | solution 1 for WeilConjectures.Etale.derivedCompIso_Q
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:07.807027+00:00
-- url     : https://prove2.me/submissions/0018c470-9e67-4b51-8ea6-8818e72fe03b

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedCompIso_Q`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Lecture

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The composition isomorphism of derived exact functors on the image of a complex -/
theorem _root_.solution (P : CochainComplex C ℤ) :
    (derivedCompIso F H).hom.app (DerivedCategory.Q.obj P) =
      H.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        H.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj P) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)).hom.app P) ≫
        (F ⋙ H).mapDerivedCategoryFactors.inv.app P := by
  let W := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory E)
  have := congrArg (fun t ↦ t.app P) (W.map_preimage
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors H.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) H.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)) DerivedCategory.Q ≪≫
      (F ⋙ H).mapDerivedCategoryFactors.symm).hom)
  refine this.trans ?_
  simp

end Lecture

end WeilConjectures.Etale
end

end
