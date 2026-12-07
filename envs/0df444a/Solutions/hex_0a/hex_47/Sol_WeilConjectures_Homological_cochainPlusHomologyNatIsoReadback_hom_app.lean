-- Prove2me | solution 1 for WeilConjectures.Homological.cochainPlusHomologyNatIsoReadback_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:33:58.549161+00:00
-- url     : https://prove2.me/submissions/5f8c26f3-3cda-4e90-b7ce-5adb55ae4c9e

import Mathlib
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat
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
# Solution of `WeilConjectures.Homological.cochainPlusHomologyNatIsoReadback_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (plusQIso)
open WeilConjectures.PoincareDuality.TraceFK (cochainPlusHomologyNatIsoReadback)

namespace WeilConjectures.Homological

section Homologie

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

open private WeilConjectures.PoincareDuality.TraceFK.cochainPlusHomologyNatIso from Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat

omit [HasDerivedCategory D] in

/-- Reading cohomology of a bounded below complex in the derived category -/
theorem _root_.solution (K : CochainComplex.Plus C) (n : ℤ) :
    (cochainPlusHomologyNatIsoReadback C n).hom.app K =
      (DerivedCategory.homologyFunctor C n).map (plusQIso K).hom ≫
        (DerivedCategory.homologyFunctorFactors C n).hom.app K.obj := by
  simp only [cochainPlusHomologyNatIsoReadback,
    WeilConjectures.PoincareDuality.TraceFK.cochainPlusHomologyNatIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.symm_hom, NatIso.ofComponents_hom_app, Category.id_comp]
  erw [Category.id_comp]
  rfl

end Homologie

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

end Resolution

end WeilConjectures.Homological
end

end
