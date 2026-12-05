-- Prove2me | solution 1 for WeilConjectures.Homological.exactPlusSingleNatIso_hom_app_iota
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:06.204341+00:00
-- url     : https://prove2.me/submissions/dbc4f0b6-16e5-47fe-9615-e6348e9e227e

import Mathlib
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactPlusSingleNatIso_hom_app_iota`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)

namespace WeilConjectures.Homological

section Carre

variable {C D : Type*}
  [Category* C]
  [Category* D]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  (F : C ⥤ D)
  [F.Additive]
  [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]
  {Y : C}
  (R : InjectiveResolution Y)
  (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

omit R R' ψ in

/-- Two identifications $F^+(X[0])\cong(FX)[0]$ agree -/
theorem _root_.solution (X : C) :
    DerivedCategory.Plus.ι.map ((exactPlusSingleNatIso F 0).hom.app X) =
      (F.mapDerivedCategorySingleFunctor 0).hom.app X := by
  let hFF : Functor.FullyFaithful
      ((Functor.whiskeringRight C (DerivedCategory.Plus D) (DerivedCategory D)).obj
        DerivedCategory.Plus.ι) :=
    (ObjectProperty.fullyFaithfulι _).whiskeringRight C
  let e := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pullPlusιIso F) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso C 0) _ ≪≫
    F.mapDerivedCategorySingleFunctor 0 ≪≫
    Functor.isoWhiskerLeft F (DerivedCategory.Plus.singleFunctorιIso D 0).symm ≪≫
    (Functor.associator _ _ _).symm
  have h := NatTrans.congr_app (hFF.map_preimage e.hom) X
  change DerivedCategory.Plus.ι.map ((hFF.preimageIso e).hom.app X) = e.hom.app X at h
  change DerivedCategory.Plus.ι.map ((hFF.preimageIso e).hom.app X) = _
  refine h.trans ?_
  simp only [e, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    DerivedCategory.Plus.singleFunctorιIso, pullPlusιIso,
    ObjectProperty.liftCompιIso, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  all_goals first | rfl | (erw [Category.id_comp, Category.id_comp, Category.comp_id])

end Carre

section Resolution

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {P : A ⥤ C}
  {P' : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [P.Additive]
  [P'.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects]
  {X : A}
  (R : InjectiveResolution X)
  (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

end Resolution

end WeilConjectures.Homological
end

end
