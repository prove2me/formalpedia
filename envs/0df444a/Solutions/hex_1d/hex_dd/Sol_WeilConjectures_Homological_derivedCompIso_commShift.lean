-- Prove2me | solution 1 for WeilConjectures.Homological.derivedCompIso_commShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:08.680232+00:00
-- url     : https://prove2.me/submissions/b819cf45-b713-43a6-b78d-b340468fb0b6

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Theorems.hex_56.hex_60.Thm_WeilConjectures_Homological_natTransCommShift_of_whiskerLeft_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedCompIso_commShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)

namespace WeilConjectures.Homological

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

private instance shp5_mapHCComp {F : C ⥤ D} {H : D ⥤ E} {K : C ⥤ E} [F.Additive] [H.Additive] [K.Additive]
    (e : F ⋙ H ≅ K) :
    NatTrans.CommShift (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom ℤ := ⟨fun a ↦ by
  ext L i
  simp [Functor.commShiftIso_comp_hom_app, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Functor.mapHomologicalComplexCompIso, CochainComplex.shiftFunctor_map_f']
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]⟩

/-- The composition isomorphism of derived exact functors commutes with shifts -/
theorem _root_.solution (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    NatTrans.CommShift (derivedCompIso F H).hom ℤ := by
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  have hw : Functor.whiskerLeft Q (derivedCompIso F H).hom =
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight F.mapDerivedCategoryFactors H.mapDerivedCategory ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) H.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℤ)) DerivedCategory.Q ≪≫
        (F ⋙ H).mapDerivedCategoryFactors.symm).hom :=
    (Localization.fullyFaithfulWhiskeringLeft Q (HomologicalComplex.quasiIso C (.up ℤ))
      (DerivedCategory E)).map_preimage _
  have : NatTrans.CommShift (Functor.whiskerLeft Q (derivedCompIso F H).hom) ℤ := by
    rw [hw]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  exact natTransCommShift_of_whiskerLeft_localization Q (HomologicalComplex.quasiIso C (.up ℤ)) _

end WeilConjectures.Homological
end

end
